# Nonogram Solver

![Bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/1hjhgjsea-wq/makefun-nonogram-solver-01-run-20261202/rank.svg)
![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/1hjhgjsea-wq/makefun-nonogram-solver-01-run-20261202/reward.svg)

Entry for the make.fun program bounty **"Build the best nonogram solver,
2 December 2026"** (`nonogram-solver-01-run-20261202`).

## What it does

`main.ts` (Node 22, standard library only) reads each instance's
`puzzle.txt` — width and height, then the block lengths of every row and
every column — from `/input/<id>/` (`MAKEFUN_INPUT_DIR` overrides) and
writes a grid satisfying every clue to `/output/<id>/solution.txt`
(`MAKEFUN_OUTPUT_DIR` overrides), `'#'` filled and `'.'` empty, one line a
row. It answers all 10 instances of a set in one run, in about 14 seconds
on the practice set, and its output is deterministic: every cut-off is a
work count (line analyses), never the wall clock, so two runs on the same
set write byte-identical answers.

## Approach

Exact line solving by dynamic programming: for every line, the set of
placements consistent with the cells known so far (prefix/suffix tables
plus exact placement counts), and a cell is forced when every consistent
placement agrees on it. Lines propagate to a fixed point, with only the
lines crossing a changed cell re-analysed. When propagation stalls, a
deterministic depth-first search branches on the most constrained line
(fewest consistent placements): whole-line placements while there are few
of them, otherwise the cell whose fill fraction over the line's placements
is farthest from a coin flip, majority value first. Each puzzle gets a
work share sized by its area, so a hard puzzle cannot starve the rest of
the set, and a puzzle the search does not finish is still answered in the
stated format (unknown cells empty).

## Practice score

500,000 / 1,000,000 on the kit's practice set (5 of 10 solved: the four
small puzzles and one medium one), against the house baseline line-guess
1.0.0's 200,000 on the same set. The four large puzzles resist this
search: their clues are loose (about half the cells filled, a dozen blocks
a row), line solving alone leaves ~99% of the cells unknown, and the
single-line fill fractions sit near a half, so neither propagation nor
marginal-guided guessing gains traction there.
