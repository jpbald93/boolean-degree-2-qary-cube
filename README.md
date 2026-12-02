# A formal proof that Boolean degree-2 functions on the q-ary cube depend on at most q+1 variables

Lean 4 / Mathlib formalisation accompanying the paper `paper.pdf` (LaTeX source `paper.tex`).

Release `v1.0.1` (2 December 2026) refreshes the paper after the layer 13--15 audit: the Lean tree and
`code/` are unchanged from `v1.0.0`.

The theorem is `R2Q.main_bound`: a Boolean function of degree at most 2 on `Z_q^n` has at most
`max (q + 1) 4` relevant variables, so `R_{2,q} = q + 1` for `q ≥ 3`. It is proved in full and depends
only on the three standard axioms `[propext, Classical.choice, Quot.sound]`; there is no `sorry`,
`admit` or `native_decide` anywhere under `R2Q/`.

The mathematics is Yuran Xiu's (2026), proved there with a stronger structure theorem. This is an
independent proof by a graph-theoretic route — links, the interaction graph, Seinsche's theorem and a
line-family count — and the paper claims no priority for the result.

## Layout

| path | what it is |
|---|---|
| `R2Q/` | the development: 23 modules, 2,405 lines |
| `R2Q.lean` | the default build target |
| `checks/Axioms.lean` | the axiom print for `main_bound` |
| `check.sh` | builds, prints the axioms of `main_bound`, requires the three standard ones, and rejects `sorry`/`admit`/`native_decide` |
| `code/` | the `q = 3` enumeration of the paper: two independent counting methods and a CP-SAT check, `python3 check_all.py` |
| `PIN.md` | toolchain, Mathlib revision, job count, axiom line |
| `REPORT_COMPLETION.md` | completion receipt with the SHA-256 of every module |
| `reports/` | the layer 13--15 audit reports: blind re-statement and comparison, restatement audit, literature claims, reconciliation |
| `paper.pdf`, `paper.tex` | the paper |

## Build and check

Requires [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.33.1`, and a Mathlib
checkout at `0df444a360` (see `PIN.md` for the git pin to use in `lakefile.toml`).

```
lake build      # -> Build completed successfully (8730 jobs).
bash check.sh   # -> CHECK PASS (main_bound, standard axioms only)
```

The job count is from the machine the proof ran on, with Mathlib at the pin above; `check.sh` prints the
axiom line and refuses anything that is not `[propext, Classical.choice, Quot.sound]`.

## What is not here

No tamper or mutation battery has been run on this tree. The post-release audits --- a blind
re-statement with its bidirectional comparison, an independent restatement audit of the 41 declarations
the proof depends on, and the claim-by-claim literature comparison --- are in `reports/`. The `q = 3` enumeration is Python, not Lean.
