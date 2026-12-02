# Pin

| item | value |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` (elan) |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (2026-08-21) |
| package | `R2Q`, default target `R2Q` |
| `lake build` | `Build completed successfully (8730 jobs).` |
| `#print axioms R2Q.main_bound` | `[propext, Classical.choice, Quot.sound]` |
| modules | 23 files under `R2Q/` plus the root `R2Q.lean`, 2,405 lines |
| forbidden constructs | none (`sorry`, `admit`, `native_decide`) |

`lakefile.toml` as committed carries a local `path` dependency for Mathlib, the checkout the proof ran
on. On another machine, replace the `[[require]]` block with the git pin:

    [[require]]
    name = "mathlib"
    git = "https://github.com/leanprover-community/mathlib4"
    rev = "0df444a360eaa60ab8c11dca51a86af692955474"

`lake-manifest.json` records the full dependency set that produced the job count above.

File hashes: the receipt `REPORT_COMPLETION.md` lists the SHA-256 of every module at the moment the
axiom print was taken, and `git ls-files -s` at tag `v1.0.1` pins the same bytes in git (the Lean tree
is unchanged from `v1.0.0`).
