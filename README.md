# nonogram-solver

A nonogram solver written in plain JavaScript (in a `.ts` file, no TypeScript
syntax), built for make.fun's "Build the best nonogram solver, 2 December
2026" bounty.

## How it works

- **Exact line solving** by dynamic programming: for each row/column it
  computes the set of consistent block placements and forces every cell that
  is the same in all of them. Verified against brute force on 20,000 random
  lines.
- **Constraint propagation** to a fixed point across rows and columns.
- **Probing**: when propagation stalls, it tries both values of a cell with
  propagation; a value that contradicts forces the other one.
- **Depth-first search** branching on the line with the fewest consistent
  placements, with a single-cell fallback. The search is trail-based
  (assignments are undone on backtrack instead of copying the grid) and all
  budgets are counted in work (search nodes), never wall clock, so two runs
  write byte-identical outputs.

## Usage

Run as `node /bot/main.ts` (Node 22). It reads `/input/<id>/puzzle.txt` for
each puzzle id and writes `/output/<id>/solution.txt` (`#` filled, `.`
empty). Locally, set `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` (and
`MAKEFUN_DEBUG=1` for per-puzzle logging).

## Result

On the practice set it solves 5 of 10 puzzles (i001–i004, i006) in ~18 s,
well inside the 60 s wall; the official baseline (line-guess) solves 2.
