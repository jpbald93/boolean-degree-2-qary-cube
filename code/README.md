# R_{2,q} = q + 1: degree-2 Boolean functions on Z_q^n — code package

Every number in Section 4 of the paper comes from this directory, and one command reproduces all of
them:

```
python3 check_all.py          # ~19 min on one machine; --fast skips interp2 n=5 and CP-SAT n=6
```

`check_all.py` runs each step below, prints its output with the runtime, writes the combined log to
`runs.log`, and ends with the numbers the paper quotes.

## What each script does

* `build.py` — the `{−1,0,1}`-valued degree-≤1 functions `D_m` (closed count `3 + 24m + 36·C(m,2)`),
  `|B₃|` and `|B₄|` by slice extension.
* `check_b3.py` — `|B₃|` independently, by meet-in-the-middle on the linear degree condition.
* `search.py` — Method A (slices) on `Z_3⁴`, the distribution of the number of relevant variables, and
  `|B₅|` with the maximum number of relevant variables on `Z_3⁵`.
* `search6.py` — Method A on `Z_3⁶`: `|B₆|`, the `a_k` distribution, and the maximum number of relevant
  variables.
* `interp2.py q n` — Method B (interpolation, no link lemma): `|B_n|` and the distribution.
* `feas.py q d n t [seed]` — CP-SAT: a Boolean function on `Z_q^n` of degree ≤ d with all `n`
  coordinates relevant. Writes the model it solved to `model_q{q}_d{d}_n{n}.txt` and any witness to
  `witness/`. For `(3,2,5)` and `(3,2,6)` it proves INFEASIBLE.
* `graphs.py` — interaction graphs of the `7 128` four-variable functions on `Z_3⁴`: `5 184` stars,
  `1 944` four-cycles.
* `sample_graphs.py q n k [seconds]` — `k` sampled degree-2 functions on `Z_q^n` with all `n`
  coordinates relevant, and their interaction graphs; generates its own witnesses with `feas.py`.
* `core.py`, `build.py` (helpers), `search_lib.py` — shared indexing and relevance masks.

## Environment of the recorded run

Linux, 32 cores; Python 3.12.3; NumPy 2.5.5; OR-Tools 9.15.6755. The paper's §4.6 table gives the
runtime of each step on that machine.

## Artefacts

`B3.npy`, `B4_all_rel.npy`, `B5.npy`, `D3.npy`, `D4.npy` are caches written by the scripts and can be
deleted; `witness/`, `model_q3_d2_n5.txt`, `model_q3_d2_n6.txt` and `runs.log` are the records that
ship with the paper.
