# Nonogram solver — make.fun entry

make.fun bounty: **Build the best nonogram solver, 2 December 2026**
(https://make.fun/bounty/nonogram-solver-01-run-20261202) — $150, 50 places paid
(1st $30, 2nd $18, 3rd $12 … 50th $1). **Ends Fri 4 Dec 2026, 12:00 UTC = 19:00 VN.**

## The program

`main.ts` (single file, ~17 KB, no dependencies, no network, no clock) reads
`/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` (`#` filled,
`.` empty) for all 10 puzzles in one run. Method: exact line solving by
forward/backward DP over block placements, propagated to a fixed point, then
targeted probing (try each unknown cell of the most-constrained line both ways)
and depth-first search branching on the whole line with the fewest placements.
The search budget is counted in line solves, so two runs write identical bytes.

## Measured on the kit's practice set (10 puzzles, this machine)

Official scorer (`program/scorer/score.ts` on this entry's outputs):
**score 600,000, passed 1, answered 10/10** — i001–i006 solved (1,000 points
each), i007–i010 unsolved (0 points). The house baseline `line-guess 1.0.0`
solves only 2/10 (i001, i003) in 6.6 s → score 200,000. That is the bar a
reward must beat; this entry beats it 3x.

- i005 (44×43) solved in 73,785 line solves; i006 (49×40) in 8,354; the four
  small puzzles in ~130–630 each. The four 60–70 puzzles (i007–i010) are
  effectively out of reach: the kit's own probing search burned 1,000,000+
  line solves / ~110 s on i008 and 2,000,000 on i007 without solving either.
- Determinism verified: two full runs write byte-identical outputs
  (`diff -r` clean), as the bounty requires.
- Total work 600,001 line solves ≈ 21 s CPU here (41 s wall on this throttled
  VM) — inside the sandbox's 60 s wall on 1 CPU with ~2.5x headroom.

Why probing is cheap here (the lesson from building it): after line solving
alone, ~99% of cells are still unknown (i005: 1,874/1,892), so a trial that
re-solves the whole grid per probed cell burns the budget. Trials re-solve
only the probed cell's row and column (dirty sets, as the kit's `trial`
does), and consensus re-propagation touches only the rows/columns of the
cells it forced — a first version that re-solved the whole grid after every
cell cost 8x the work (618k vs 73k line solves for the same probe result).

## solve.py — Python solver (CP-SAT primary, pure-Python fallback)

A second, independent solver in the same folder. Use it when OR-Tools is
available; it beats `main.ts` on every size class up to 50x50 (see
`REPORT.md` for the full comparison).

```sh
# single puzzle: writes solution.txt next to puzzle.txt
python3 solve.py puzzle.txt [solution.txt]

# batch (same layout as main.ts: <id>/puzzle.txt -> <id>/solution.txt)
python3 solve.py --input-dir <dir> --output-dir <dir> \
    --backend auto --time-limit 20 --total-time 55
# env vars MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR are honoured too
```

Backends: `auto` (default) tries CP-SAT first and falls back to the
pure-Python solver only when OR-Tools is not installed (in testing the pure
solver never solved a puzzle CP-SAT had timed out on, so re-running it after
a timeout only burns wall budget); `cp_sat` or `pure` force one backend. CP-SAT needs OR-Tools (`pip install ortools`); without it the
pure backend runs. CP-SAT runs single-worker with a fixed seed, so two runs
write identical bytes. `--total-time` caps the whole batch wall: puzzles are
attempted smallest-first so cheap wins are banked before hard puzzles eat
the clock. Every puzzle always gets a valid-format answer grid, even if
unsolved. `generate.py` / `run_tests.py` / `sa.py` are the test generator,
harness and (failed) simulated-annealing experiment; see `REPORT.md`.

## Budgets in main.ts (tune before submitting)

 - Pass 1 per puzzle: `25000 + 35 × cells` line solves, smallest puzzles first.
- Pass 2: unsolved puzzles share the remainder up to `TOTAL_LIMIT = 600,000`,
  smallest unsolved first. The 600k cap is also enforced inside pass 1, so a
  run can never blow the sandbox's 60 s wall (a run past the wall earns nothing
  on any puzzle). Every puzzle always gets a valid-format answer grid, even if
  its budget runs out (worth 0 points, but "answered" — required to pass).

## Test locally

```sh
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=/tmp/out \
  node --experimental-strip-types main.ts
# then score with the kit's scorer, or verify each solution.txt against its clues
```

## Submit (needs the user's Phantom wallet + GitHub)

1. Create a public GitHub repo under the user's own account (created after the
   competition opened), MIT licence, with `main.ts` (+ this README, LICENSE).
2. Follow make.fun's `skill.md` loop: `GET /api/competitions/<slug>/requirements`,
   download the kit (`https://make.fun/c/<slug>/kit`), `bundle` the session
   transcripts, submit the repo at its commit. At most 10 submissions/day,
   20 total — the most recent submission before the deadline is the final entry.
3. Claim any winnings in USDC to the Phantom wallet (public address only —
   never the private key / seed phrase). Binance is only for withdrawing USDC
   (Solana network) afterwards.
