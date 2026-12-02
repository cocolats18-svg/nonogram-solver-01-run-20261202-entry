# Nonogram Solver — Ten Puzzles, One Run

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/cocolats18-svg/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/cocolats18-svg/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

One program that answers all ten nonogram instances in a single run. It reads
each `puzzle.txt` (width, height, then the block lengths of every row and every
column) and writes a `solution.txt` grid (`#` filled, `.` empty) that satisfies
every clue. Any clue-satisfying grid counts — the solver finds one per puzzle.

## Method

Exact line solving plus search, in a single self-contained `main.ts` (Node 22,
no dependencies, no installs):

- **Line DP.** Each row and column is solved exactly by a forward/backward
  placement dynamic program that forces every cell all consistent placements
  agree on, reusing scratch buffers so the hot loop allocates nothing.
- **Propagation to a fixed point.** Solved lines mark their crossing lines
  dirty; only dirty lines are re-solved, so a search node re-solves just the
  lines its branch touched, never the whole grid.
- **Cell probing at the root.** Every unknown cell is tried both ways under
  seeded propagation; a value that contradicts is ruled out and the cell is
  forced the other way. Rounds repeat while they keep fixing cells — on
  collapsing puzzles the forces compound and the grid falls apart into a
  nearly-solved state.
- **Line probing with intersection.** At a stuck node, the most constrained
  lines are probed placement by placement; the survivors are intersected, and
  any cell every survivor agrees on is forced. The search then descends into
  the already-propagated survivors, so probing costs little over plain
  depth-first search.
- **Budgeted, deterministic work.** All work is counted in line solves and
  probe trials, never wall-clock time, and there is no randomness — two runs
  write byte-identical outputs. Puzzles are attempted smallest first, and
  unsolved ones share whatever budget is left.

## Practice result

On the kit's practice set (10 puzzles, 22×17 up to 65×69), the solver scores
**6/10 (600,000/1,000,000)** in **34 seconds** wall time on the local VM —
inside the 60-second budget. Per puzzle (work counted in line solves):

| puzzle | size | result | work used |
|--------|------|--------|-----------|
| i001 | 22×17 | solved | 131 |
| i002 | 23×20 | solved | 736 |
| i003 | 30×24 | solved | 273 |
| i004 | 26×21 | solved | 296 |
| i005 | 44×43 | solved | 234,486 |
| i006 | 49×40 | solved | 61,380 |
| i007 | 61×66 | unsolved | 275,001 (cap) |
| i008 | 60×67 | unsolved | 275,004 (cap) |
| i009 | 65×69 | unsolved | 275,067 (cap) |
| i010 | 65×68 | unsolved | 275,006 (cap) |

The four largest puzzles (i007–i010, 60–70 cells a side) do not collapse
under probing — a probe round finds about one forced cell in eight thousand
trials — and their search trees do not converge inside the budget, so they
are left as best-effort partial grids. The small and mid-size puzzles solve
fast because probing collapses them: on i005 the forces compound across
rounds (37, 43, 36, 24, 46, 42, 20, 29, then 116) until only 26 cells are
unknown and search finishes in 7 nodes.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt`, writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` for every `<id>`. Defaults are
`/input` and `/output` when the variables are unset.
