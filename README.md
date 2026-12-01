# htm-two-phase-solver

A deterministic Rubik's Cube solver for the [make.fun Rubik's Cube Solver bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129).

![bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)
![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Chuongvanmanh/htm-two-phase-solver/rank.svg)
![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Chuongvanmanh/htm-two-phase-solver/reward.svg)

The solver uses Kociemba's two-phase search over six views of a cube (three axes, each with and without inversion) and tries up to two non-H pre-moves before the main search. Exact phase-1 distances on three axes, a corner pattern database, and phase-2 pruning tables guide an iterative-deepening search. Work is budgeted by node counts rather than wall time, so runs are reproducible: under the 60 second limit the whole 10-cube set is solved with the same solutions on every run.

Bounty page: https://make.fun/bounty/rubiks-cube-solver-01-run-20261129
