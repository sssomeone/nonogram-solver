// Nonogram solver: exact DP line solving to a fixpoint, probing (a value
// whose trial propagation contradicts is ruled out), then deterministic
// depth-first search. Reads /input/<id>/puzzle.txt (or MAKEFUN_INPUT_DIR),
// writes /output/<id>/solution.txt (or MAKEFUN_OUTPUT_DIR). Every budget is
// a count of nodes or probe attempts, never the clock, so two runs write
// identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Budgets. A puzzle that runs out is answered with its partial grid (unknown
// cells empty): a valid format, worth 0 points, while the other puzzles
// still score.
const NODES_PER_PUZZLE = 1000;
const NODES_TOTAL = 10000;
const PROBES_PER_PUZZLE = 1000;
const ROOT_PROBES_PER_PUZZLE = 20000;

let nodesLeft = NODES_TOTAL;
let probesLeft = PROBES_PER_PUZZLE;

// ---- scratch ------------------------------------------------------------
// One shared scratch for the DP tables (max line 70 cells, max 40 blocks).
// lineTables writes into these; callers use them before the next call.
const SCR_W = 41;
const SCR_N = 74;
const SCR_P = new Uint8Array(SCR_N * SCR_W);
const SCR_S = new Uint8Array(SCR_N * SCR_W);
const SCR_C = new Float64Array(SCR_N * SCR_W);
const SCR_CS = new Float64Array(SCR_N * SCR_W);
const SCR_KNOWN = new Uint8Array(SCR_N);
const SCR_BAD = new Uint16Array(SCR_N + 1);
const SCR_FILL = new Uint16Array(SCR_N + 1);
const SCR_VS = new Uint16Array(SCR_W * SCR_N);
const SCR_CHANGED = new Uint8Array(SCR_N);

// ---- line tables --------------------------------------------------------
// A line is `cells` (0 unknown, 1 filled, 2 empty) of length n with `clue`
// block lengths. The line is padded with one forced-empty cell at each end,
// so every block has a separator on both sides and the recurrences are uniform.
// P[i][j]: the first j blocks fit in the first i padded cells.
// S[i][j]: the last j blocks fit in padded cells [i, n2).
// C[i][j]: how many ways the first j blocks fit in the first i padded cells,
// saturated at CAP (used only to pick the most constrained line).
// CS[i][j]: how many ways the last j blocks fit in padded cells [i, n2),
// saturated at CAP (used for the majority value of a cell).
function lineTables(cells, clue) {
  const n = cells.length;
  const k = clue.length;
  const n2 = n + 2;
  const known = SCR_KNOWN;
  const bad = SCR_BAD;
  const P = SCR_P;
  const S = SCR_S;
  const C = SCR_C;
  const CS = SCR_CS;
  const W = k + 1;
  const CAP = 100000;
  known[0] = EMPTY;
  known[n2 - 1] = EMPTY;
  for (let i = 0; i < n; i++) known[i + 1] = cells[i];
  bad[0] = 0;
  for (let i = 0; i < n2; i++) bad[i + 1] = bad[i] + (known[i] === EMPTY ? 1 : 0);
  const filledOk = (a, b) => bad[b + 1] - bad[a] === 0;
  P[0] = 1;
  C[0] = 1;
  for (let j = 1; j <= k; j++) { P[j] = 0; C[j] = 0; }
  for (let i = 1; i <= n2; i++) {
    P[i * W] = known[i - 1] !== FILLED && P[(i - 1) * W] ? 1 : 0;
    C[i * W] = known[i - 1] !== FILLED ? C[(i - 1) * W] : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      let v = 0;
      let c = 0;
      if (known[i - 1] !== FILLED && P[(i - 1) * W + j]) v = 1;
      if (known[i - 1] !== FILLED) c += C[(i - 1) * W + j];
      if (i >= len && filledOk(i - len, i - 1)) {
        const prevOk = i - len === 0 ? j - 1 === 0 : known[i - len - 1] !== FILLED && P[(i - len - 1) * W + j - 1];
        if (prevOk) {
          v = 1;
          c += i - len === 0 ? (j - 1 === 0 ? 1 : 0) : C[(i - len - 1) * W + j - 1];
        }
      }
      P[i * W + j] = v;
      C[i * W + j] = c > CAP ? CAP : c;
    }
  }
  S[n2 * W] = 1;
  for (let j = 1; j <= k; j++) S[n2 * W + j] = 0;
  for (let i = n2 - 1; i >= 0; i--) {
    S[i * W] = known[i] !== FILLED && S[(i + 1) * W] ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[k - j];
      let v = 0;
      if (known[i] !== FILLED && S[(i + 1) * W + j]) v = 1;
      else if (i + len <= n2 && filledOk(i, i + len - 1)) {
        if (i + len === n2) {
          if (j - 1 === 0) v = 1;
        } else if (known[i + len] !== FILLED && S[(i + len + 1) * W + j - 1]) v = 1;
      }
      S[i * W + j] = v;
    }
  }
  // CS[i][j]: last j blocks fit in cells[i..n2). The last j blocks are
  // clue[k-j..k); placing the first of them (clue[k-j]) at [i, i+len)
  // leaves the last j-1 blocks for cells[i+len+1..n2).
  CS[n2 * W] = 1;
  for (let j = 1; j <= k; j++) CS[n2 * W + j] = 0;
  for (let i = n2 - 1; i >= 0; i--) {
    CS[i * W] = known[i] !== FILLED && CS[(i + 1) * W] ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[k - j];
      let c = 0;
      if (known[i] !== FILLED) c += CS[(i + 1) * W + j];
      if (i + len <= n2 && filledOk(i, i + len - 1)) {
        if (i + len === n2) {
          if (j - 1 === 0) c += 1;
        } else if (known[i + len] !== FILLED) c += CS[(i + len + 1) * W + (j - 1)];
      }
      CS[i * W + j] = c > CAP ? CAP : c;
    }
  }
  return { known, n2, k, P, S, C, CS, W };
}

// Solve one line exactly: returns -1 when no placement fits the known
// cells, otherwise the number of real-cell indices this line newly settles
// (written into SCR_CHANGED; cells are updated in place). O(n*k): for each
// block, the valid starts are precomputed once, with a prefix sum per block
// answering "does a valid start cover this cell" in O(1).
function solveLine(cells, clue) {
  const { known, n2, k, P, S, W } = lineTables(cells, clue);
  if (!P[n2 * W + k]) return -1;
  const n = cells.length;
  const bad = SCR_BAD;
  const filledOk = (a, b) => bad[b + 1] - bad[a] === 0;
  // vsum[t*(n2+1)+i]: valid starts of block t below i.
  const vsum = SCR_VS;
  const stride = n2 + 1;
  for (let t = 0; t < k; t++) {
    const len = clue[t];
    const base = t * stride;
    vsum[base] = 0;
    for (let s = 0; s + len <= n2; s++) {
      let ok = 0;
      if (filledOk(s, s + len - 1)) {
        const pre = s === 0 ? t === 0 : s > 0 && known[s - 1] !== FILLED && P[(s - 1) * W + t];
        if (pre) {
          if (s + len < n2 && known[s + len] === FILLED) ok = 0;
          else {
            const after = s + len === n2 ? k - t - 1 === 0 : S[(s + len + 1) * W + (k - t - 1)];
            if (after) ok = 1;
          }
        }
      }
      vsum[base + s + 1] = ok;
    }
    for (let i = 1; i <= n2; i++) vsum[base + i] += vsum[base + i - 1];
  }
  let changedCount = 0;
  for (let p = 1; p <= n; p++) {
    if (cells[p - 1] !== UNKNOWN) continue;
    let canFill = false;
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (P[p * W + j] && S[(p + 1) * W + (k - j)]) { canEmpty = true; break; }
    }
    for (let t = 0; t < k && !canFill; t++) {
      const len = clue[t];
      const lo = Math.max(0, p - len + 1);
      const hi = Math.min(p, n2 - len);
      const base = t * stride;
      if (lo <= hi && vsum[base + hi + 1] - vsum[base + lo] > 0) canFill = true;
    }
    if (!canFill && !canEmpty) return -1;
    if (canFill && !canEmpty) { cells[p - 1] = FILLED; SCR_CHANGED[changedCount++] = p - 1; }
    else if (canEmpty && !canFill) { cells[p - 1] = EMPTY; SCR_CHANGED[changedCount++] = p - 1; }
  }
  return changedCount;
}

// ---- puzzle -------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) {
    const s = lines[1 + y].trim();
    rows.push(s === '0' ? [] : s.split(' ').map(Number));
  }
  for (let x = 0; x < width; x++) {
    const s = lines[1 + height + x].trim();
    cols.push(s === '0' ? [] : s.split(' ').map(Number));
  }
  return { width, height, rows, cols };
}

function lineOf(grid, width, height, isRow, idx) {
  const n = isRow ? width : height;
  const cells = new Uint8Array(n);
  for (let i = 0; i < n; i++) cells[i] = grid[isRow ? idx * width + i : i * width + idx];
  return cells;
}

function writeLine(grid, width, height, isRow, idx, cells) {
  const n = isRow ? width : height;
  for (let i = 0; i < n; i++) grid[isRow ? idx * width + i : i * width + idx] = cells[i];
}

function firstUnknown(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return i;
  return -1;
}

// Propagate line solving with a worklist: only lines crossing a cell that
// just changed are re-solved. `seed` is the initial worklist (null = all
// lines); a child grid that differs from a propagated parent in one line
// only needs that line seeded. Returns 'solved' | 'stuck' | 'bad'.
// Queue entries are single integers: idx*2 + (isRow ? 1 : 0).
const PROP_ROWQ = new Uint8Array(SCR_N);
const PROP_COLQ = new Uint8Array(SCR_N);
const PROP_QUEUE = new Uint16Array(2 * SCR_N);
function propagate(grid, puzzle, seed) {
  const { width, height, rows, cols } = puzzle;
  const rowQ = PROP_ROWQ;
  const colQ = PROP_COLQ;
  const queue = PROP_QUEUE;
  rowQ.fill(0);
  colQ.fill(0);
  let qLen = 0;
  const push = (isRow, idx) => {
    if (isRow) { if (!rowQ[idx]) { rowQ[idx] = 1; queue[qLen++] = idx * 2 + 1; } }
    else if (!colQ[idx]) { colQ[idx] = 1; queue[qLen++] = idx * 2; }
  };
  if (seed) {
    for (const [isRow, idx] of seed) push(isRow, idx);
  } else {
    for (let y = 0; y < height; y++) push(1, y);
    for (let x = 0; x < width; x++) push(0, x);
  }
  for (let head = 0; head < qLen; head++) {
    const code = queue[head];
    const isRow = (code & 1) === 1;
    const idx = code >> 1;
    if (isRow) rowQ[idx] = 0; else colQ[idx] = 0;
    const cells = lineOf(grid, width, height, isRow, idx);
    const changedCount = solveLine(cells, isRow ? rows[idx] : cols[idx]);
    if (changedCount < 0) return 'bad';
    if (changedCount === 0) continue;
    writeLine(grid, width, height, isRow, idx, cells);
    for (let q = 0; q < changedCount; q++) push(isRow ? 0 : 1, SCR_CHANGED[q]);
  }
  return firstUnknown(grid) < 0 ? 'solved' : 'stuck';
}

// Enumerate every placement of `clue` on `cells` (values FILLED/EMPTY per
// real cell), up to `cap` placements; returns null when there are more.
// A placement is consistent with the known cells by construction: gaps
// between blocks hold no filled-known cell, blocks avoid empty-known cells,
// and the P/S tables certify the remaining blocks fit.
function enumeratePlacements(cells, clue, cap) {
  const { known, n2, k, P, S, W } = lineTables(cells, clue);
  if (!P[n2 * W + k]) return [];
  const fill = SCR_FILL;
  fill[0] = 0;
  for (let i = 0; i < n2; i++) fill[i + 1] = fill[i] + (known[i] === FILLED ? 1 : 0);
  const gapClean = (a, b) => a > b || fill[b + 1] - fill[a] === 0;
  const out = [];
  const assign = new Uint8Array(n2).fill(EMPTY);
  let overflow = false;
  function rec(t, pos, prevEnd) {
    if (overflow) return;
    if (out.length >= cap) { overflow = true; return; }
    if (t === k) {
      if (gapClean(prevEnd + 1, n2 - 1)) out.push(assign.slice(1, cells.length + 1));
      return;
    }
    const len = clue[t];
    for (let s = pos; s + len <= n2; s++) {
      if (!gapClean(prevEnd + 1, s - 1)) continue;
      let ok = true;
      for (let q = s; q < s + len; q++) if (known[q] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + len < n2 && known[s + len] === FILLED) continue;
      const after = s + len === n2 ? k - t - 1 === 0 : S[(s + len + 1) * W + (k - t - 1)];
      if (!after) continue;
      for (let q = s; q < s + len; q++) assign[q] = FILLED;
      rec(t + 1, s + len + 1, s + len - 1);
      for (let q = s; q < s + len; q++) assign[q] = EMPTY;
      if (overflow) return;
    }
  }
  rec(0, 0, -1);
  return overflow ? null : out;
}

// For the real cell at position `pos` in `cells`, count how many of the
// line's placements fill it versus leave it empty. Returns FILLED when
// filling is in the majority, else EMPTY. Counts are exact up to the CAP
// saturation in C/CS.
function majorityValue(cells, clue, pos) {
  const { known, n2, k, C, CS, W } = lineTables(cells, clue);
  const p = pos + 1; // padded index
  const total = C[n2 * W + k];
  if (total === 0) return FILLED;
  const bad = SCR_BAD;
  const filledOk = (a, b) => bad[b + 1] - bad[a] === 0;
  let fill = 0;
  for (let t = 0; t < k; t++) {
    const len = clue[t];
    const lo = Math.max(0, p - len + 1);
    const hi = Math.min(p, n2 - len);
    for (let s = lo; s <= hi; s++) {
      // Block t starts at s: its cells must not be empty-known, and the
      // separator cells on both sides must not be filled-known.
      if (!filledOk(s, s + len - 1)) continue;
      if (s > 0 && known[s - 1] === FILLED) continue;
      if (s + len < n2 && known[s + len] === FILLED) continue;
      // The first t blocks fit in cells [0, s-1), leaving s-1 as separator.
      const before = s === 0 ? (t === 0 ? 1 : 0) : C[(s - 1) * W + t];
      if (!before) continue;
      const after = s + len === n2 ? (k - t - 1 === 0 ? 1 : 0) : CS[(s + len + 1) * W + (k - t - 1)];
      fill += before * after;
      if (fill > total) fill = total + 1;
    }
  }
  return fill * 2 > total ? FILLED : EMPTY;
}

// How many placements a line has (saturated at CAP in lineTables' C table).
function placementCount(cells, clue) {
  const { n2, k, C, W } = lineTables(cells, clue);
  return C[n2 * W + k];
}

// Pick the branch line: among the two lines with the fewest unknown cells,
// the one with the fewest placements. Returns null when nothing is unknown.
function pickBranch(grid, puzzle) {
  const { width, height, rows, cols } = puzzle;
  const cands = [];
  for (let y = 0; y < height; y++) {
    let open = 0;
    for (let x = 0; x < width; x++) if (grid[y * width + x] === UNKNOWN) open++;
    if (open > 0) cands.push([open, 1, y]);
  }
  for (let x = 0; x < width; x++) {
    let open = 0;
    for (let y = 0; y < height; y++) if (grid[y * width + x] === UNKNOWN) open++;
    if (open > 0) cands.push([open, 0, x]);
  }
  if (cands.length === 0) return null;
  cands.sort((a, b) => a[0] - b[0]);
  let branch = null;
  for (let i = 0; i < Math.min(2, cands.length); i++) {
    const [, isRow, idx] = cands[i];
    const cells = lineOf(grid, width, height, isRow, idx);
    const count = placementCount(cells, isRow ? rows[idx] : cols[idx]);
    if (!branch || count < branch.count) branch = { isRow, idx, count, cells };
  }
  return branch;
}

// Probe the unknown cells of one line: try each value with seeded
// propagation; a contradicting value is ruled out. Returns 'solved' (the
// completed grid in found.grid), 'changed', 'none', or 'bad'. Stops when
// the probe budget runs out.
function probeLine(grid, puzzle, isRow, idx, found) {
  const { width, height } = puzzle;
  const cells = lineOf(grid, width, height, isRow, idx);
  let changedAny = false;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] !== UNKNOWN) continue;
    if (probesLeft <= 0) break;
    const cell = isRow ? idx * width + i : i * width + idx;
    const y = Math.floor(cell / width);
    const x = cell % width;
    const seed = [[1, y], [0, x]];
    const g1 = grid.slice();
    g1[cell] = FILLED;
    probesLeft--;
    const r1 = propagate(g1, puzzle, seed);
    if (r1 === 'solved') { found.grid = g1; return 'solved'; }
    if (r1 === 'bad') {
      grid[cell] = EMPTY;
      if (propagate(grid, puzzle, seed) === 'bad') return 'bad';
      changedAny = true;
      const fresh = lineOf(grid, width, height, isRow, idx);
      for (let q = 0; q < fresh.length; q++) cells[q] = fresh[q];
      continue;
    }
    if (probesLeft <= 0) break;
    const g2 = grid.slice();
    g2[cell] = EMPTY;
    probesLeft--;
    const r2 = propagate(g2, puzzle, seed);
    if (r2 === 'solved') { found.grid = g2; return 'solved'; }
    if (r2 === 'bad') {
      grid[cell] = FILLED;
      if (propagate(grid, puzzle, seed) === 'bad') return 'bad';
      changedAny = true;
      const fresh = lineOf(grid, width, height, isRow, idx);
      for (let q = 0; q < fresh.length; q++) cells[q] = fresh[q];
    }
  }
  return changedAny ? 'changed' : 'none';
}

// Root probing: sweep every unknown cell in row-major order, repeating
// passes until one fixes nothing or the budget runs out. Uses its own
// probe counter (never the node-probing budget) and stops early when a pass
// fixes fewer than 2% of the unknowns (at least 5 cells): a low-yield
// pass means the puzzle is not probe-crackable and further passes just
// burn the budget. Returns 'solved' (found.grid), 'stuck', or 'bad'.
function probeRoot(grid, puzzle, maxProbes, found) {
  let probes = 0;
  let changed = true;
  while (changed && probes < maxProbes) {
    changed = false;
    let startUnk = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) startUnk++;
    for (let cell = 0; cell < grid.length && probes < maxProbes; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const y = Math.floor(cell / puzzle.width);
      const x = cell % puzzle.width;
      const seed = [[1, y], [0, x]];
      const g1 = grid.slice();
      g1[cell] = FILLED;
      probes++;
      const r1 = propagate(g1, puzzle, seed);
      if (r1 === 'solved') { found.grid = g1; return 'solved'; }
      if (r1 === 'bad') {
        grid[cell] = EMPTY;
        if (propagate(grid, puzzle, seed) === 'bad') return 'bad';
        changed = true;
        continue;
      }
      const g2 = grid.slice();
      g2[cell] = EMPTY;
      probes++;
      const r2 = propagate(g2, puzzle, seed);
      if (r2 === 'solved') { found.grid = g2; return 'solved'; }
      if (r2 === 'bad') {
        grid[cell] = FILLED;
        if (propagate(grid, puzzle, seed) === 'bad') return 'bad';
        changed = true;
      }
    }
    let endUnk = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) endUnk++;
    if (process.env.NG_DEBUG) console.error(`  probe pass: probes=${probes} unknown=${endUnk}`);
    if (startUnk - endUnk < Math.max(5, Math.floor(startUnk / 50))) break;
  }
  return firstUnknown(grid) < 0 ? 'solved' : 'stuck';
}

// Depth-first search. Nodes are counted in `budget` (a one-element array)
// so the search is identical every run. At each node the branch line is
// probed first; when it has very few placements, branch over whole
// placements, else over one cell, filled first.
function search(grid, puzzle, budget, seed) {
  let status = propagate(grid, puzzle, seed);
  while (status === 'stuck') {
    if (budget[0] <= 0 || nodesLeft <= 0) return null;
    const branch = pickBranch(grid, puzzle);
    if (!branch) return null;
    // Probe the branch line, but only when it is nearly determined: probing
    // a long ambiguous line costs many propagations and rarely fixes a cell.
    const branchOpen = branch.cells.reduce((a, c) => a + (c === UNKNOWN ? 1 : 0), 0);
    if (probesLeft > 0 && branchOpen <= 12) {
      const foundBox = {};
      const pr = probeLine(grid, puzzle, branch.isRow, branch.idx, foundBox);
      if (pr === 'solved') return foundBox.grid ?? grid;
      if (pr === 'bad') return null;
      if (pr === 'changed') { status = propagate(grid, puzzle, null); continue; }
    }
    budget[0]--;
    nodesLeft--;
    const { width, height, rows, cols } = puzzle;
    if (branch.count > 1 && branch.count <= 8) {
      const placements = enumeratePlacements(branch.cells, branch.isRow ? rows[branch.idx] : cols[branch.idx], 32);
      if (placements && placements.length > 1) {
        for (const place of placements) {
          const child = grid.slice();
          const pseed = [];
          for (let i = 0; i < place.length; i++) {
            if (place[i] !== branch.cells[i]) pseed.push(branch.isRow ? [0, i] : [1, i]);
          }
          writeLine(child, width, height, branch.isRow, branch.idx, place);
          const found = search(child, puzzle, budget, pseed);
          if (found) return found;
        }
        return null;
      }
    }
    let cell = -1;
    const n = branch.isRow ? width : height;
    for (let i = 0; i < n; i++) {
      const at = branch.isRow ? branch.idx * width + i : i * width + branch.idx;
      if (grid[at] === UNKNOWN) { cell = at; break; }
    }
    if (cell < 0) cell = firstUnknown(grid);
    // Try the majority value first: the value more of the branch line's
    // placements use for this cell.
    const pos = branch.isRow ? cell % width : Math.floor(cell / width);
    const first = majorityValue(branch.cells, branch.isRow ? rows[branch.idx] : cols[branch.idx], pos);
    const second = first === FILLED ? EMPTY : FILLED;
    for (const v of [first, second]) {
      const child = grid.slice();
      child[cell] = v;
      const found = search(child, puzzle, budget, [[1, Math.floor(cell / width)], [0, cell % width]]);
      if (found) return found;
    }
    return null;
  }
  return status === 'solved' ? grid : null;
}

function solvePuzzle(puzzle) {
  probesLeft = PROBES_PER_PUZZLE;
  const grid = new Uint8Array(puzzle.width * puzzle.height);
  const budget = [NODES_PER_PUZZLE];
  const nodesBefore = nodesLeft;
  const probesBefore = probesLeft;
  const foundBox = {};
  let found = null;
  if (propagate(grid, puzzle, null) === 'solved') found = grid;
  if (!found) {
    const pr = probeRoot(grid, puzzle, ROOT_PROBES_PER_PUZZLE, foundBox);
    if (pr === 'solved') found = foundBox.grid ?? grid;
    else if (pr !== 'bad') found = search(grid, puzzle, budget);
  }
  if (process.env.NG_DEBUG) {
    console.error(`puzzle ${puzzle.width}x${puzzle.height}: ${found ? 'SOLVED' : 'UNSOLVED'} nodes=${nodesBefore - nodesLeft} probes=${probesBefore - probesLeft} budgetLeft=${budget[0]}`);
  }
  const out = found ?? grid;
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    let line = '';
    for (let x = 0; x < puzzle.width; x++) {
      line += out[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    rows.push(line);
  }
  return rows.join('\n') + '\n';
}

// ---- driver -------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const text = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text);
}
