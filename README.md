# Nonogram Solver — make.fun entry

[![nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Alim-14-code/nonogram-solver-01-run-20261202-r1/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Alim-14-code/nonogram-solver-01-run-20261202-r1/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An original nonogram solver for the make.fun bounty
`nonogram-solver-01-run-20261202` (Node 22, standard library only, no
network, deterministic — no clock, no randomness; search is budgeted by
work, not by time).

## How it works

`main.ts` reads every instance under `/input/<id>/puzzle.txt` (or
`$MAKEFUN_INPUT_DIR` for local runs) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`), one line per row,
`#` filled / `.` empty.

- **Line solver:** for each row and column, a forward/backward dynamic
  program over block placements (placement counts capped at 10^12)
  computes the cells that are filled in every placement and the cells
  that are empty in every placement — including cells that are empty
  only as the separator right after a block. Iterated over all lines
  to a fixed point, with a dirty-line queue so only lines touching a
  newly set cell are re-solved.
- **Full probing:** at the root, every unknown cell is tried both ways
  with line propagation; a value that contradicts forces the other
  value. Forcing a cell re-queues the unknown cells of its row and
  column. On the practice set this collapses the 44×43 and 49×40
  puzzles almost completely.
- **Backtracking search:** when propagation and probing stall, branch
  on the line with the fewest remaining placements. Lines with few
  placements are enumerated and tried in per-cell-majority order;
  wide lines branch on their most balanced unknown cell, majority
  value first. Search is bounded by a node budget (12,000 nodes per
  puzzle); if it is ever hit, the best propagated partial grid is
  still emitted in valid format, so the instance stays answered.

## Local test

```sh
mkdir -p /tmp/nonogram-out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=/tmp/nonogram-out \
  node main.ts
```

Practice set (10 puzzles, 22×17 to 65×69): 6/10 solved — all four
small/medium puzzles (≤30 a side) and both 40–50 puzzles — in ~18 s
total, well inside the 60 s wall budget. The four 60–70 puzzles are
random planted grids at ~51% density where single-line forcing and
single-cell probing force almost nothing; they need a far larger
search tree than the per-puzzle work budget allows, so they are
emitted as valid-format partial grids (their search is cut off by
node budget, sized so the whole set still finishes in ~18 s).

## License

MIT — see `LICENSE`.
