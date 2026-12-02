# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/sssomeone/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/sssomeone/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver in a single `main.ts` (Node 22, no dependencies). It reads each puzzle's clues and writes a grid of `#` and `.` that satisfies every row and column.

How it works:

- **Exact line solving.** Each row and column is solved by dynamic programming over its block placements (prefix/suffix feasibility tables plus a placement-count table). Every cell that is filled in all placements, or empty in all placements, is deduced; the worklist propagates those deductions to crossing lines until a fixpoint.
- **Probing.** At the root, every unknown cell is tried both ways with seeded propagation; a value whose trial contradicts is ruled out, and the sweep repeats while each pass fixes at least 2% of the remaining unknowns. Probing is what cracks the 40–50-cell puzzles that line solving alone cannot finish.
- **Deterministic search.** When propagation and probing stall, depth-first search branches on the most constrained line (fewest placements among the two lines with the fewest unknowns), branching over whole placements when there are 2–8 of them and otherwise over a single cell, filled first. Every budget is a count of nodes or probe attempts, never the clock, so two runs write byte-identical output.

Practice set: 6 of 10 solved (600,000 of 1,000,000), beating the house line-guess baseline's 200,000. The four 60–70-cell puzzles are left unsolved within the node budget; a puzzle that runs out is answered with its partial grid (unknown cells empty), a valid format worth 0 points, while the other puzzles still score.

## Run it

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` (or `MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt` (or `MAKEFUN_OUTPUT_DIR`). The whole set runs in about 20–30 seconds.

---

<sub>Entered on [make.fun](https://make.fun/?ref=sssomeone&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
