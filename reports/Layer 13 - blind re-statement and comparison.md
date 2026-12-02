# Layer 13 — blind re-statement and bidirectional comparison

Paper: *Boolean degree-2 functions on the q-ary cube depend on at most q+1 variables for q ≥ 3,
formalised in Lean 4* (r2q).
Audited object: public source `paper.tex` at commit `4554fb6` (tag `v1.0.0`), byte-identical to the
local `r2q.tex` (sha256 `23cdb2b2…`, checked by `gh api` + `diff`, 2026-12-02).
Audit date: 2026-12-02.

Model lineage (independence is the point of this layer):

| role | model | wrote / reviewed what |
|---|---|---|
| paper prose | Genspark (this agent) | wrote the paper |
| Lean development | local Qwen3:32b on jack/john (proof stages) | wrote all 23 modules |
| blind writer | **Claude Fable 5.2** (`claude-fable-5-2`, medium effort) | wrote neither the paper nor the proof; saw only the blind text |
| comparator | **GPT-6.2 Astra** (`gpt-6.2-astra`) | different model from the blind writer; saw both sides and the pairing |
| Layer-14 auditor | Claude Opus 5.5 | separate layer, see `LAYER14_RESTATEMENT_AUDIT.md` |

The high-effort Fable attempt returned reasoning tokens only and no file; it was discarded. The
medium-effort run is the writer of record. This is recorded because the skill requires an auditable
writer history.

## Stage 1 — blind text

Produced with the house tool:

```
python3 AFM/tools/blind.py AFM/PaperR2Q/r2q.tex AFM/PaperR2Q/r2q_blind.txt
```

The generic run left §2.1 ("The statements in Lean") and two dangling `\ref{sec:leanform}` pointers,
because the tool strips whole `\section`s but §2.1 is a `\subsection`. Post-processing removed the
subsection and the pointers; nothing else was changed .

- **File of record:** `layers13-15/r2q_blind.txt`, 28,197 chars, 486 lines,
  sha256 `34dfca0cec229098db7ce057f7ebae356b50930b05d947c191bdfd15a4158a35`.
- **Leak check.** All 136 declarations in `R2Q/` and `R2Q.lean` were extracted by name and searched in
  the blind text: the only hits are the ordinary words **grid** and **link**, both defined
  mathematically in the prose (the grid of §3.7, the link of §3.1). No `R2Q`, `Mathlib`, `Lean`,
  `IsBool`, `DegLE2`, `nrel`, `main_bound`, `sorry`, `ZMod`, `Finset`, `\path`, `\texttt`, URL or
  repository string occurs. `grep` evidence is reproducible from the two files.
- **Sections kept:** 1 (Introduction), 2 (Setup and statements, minus the Lean subsection), 3 (all
  proof sections), 5 (Prior art), 6 (Limits). §4 (Verification) is removed entirely, including the
  enumeration, as the tool is designed to do; the enumeration is not a theorem statement and is
  covered by Layer 15 / the reconciliation.

## Stage 2 — blind writer

Prompt: one file, one theorem per numbered result, paper order, `:= by sorry`, every defined notion a
`def` with a `Blind` name, ambiguities flagged, only the blind text supplied.

- **File:** `layers13-15/R2QBlind.lean`, 195 lines, sha256
  `464ba58bb268de84d65c825f2e074470ac4a617a8e4623eeda759e52db022ae9`.
- **Count:** `grep -cE '^(theorem|lemma) blind_'` = **9**, matching the 9 numbered theorem-like
  results (Theorem 2.1; Lemmas 2.2, 2.3, 3.1, 3.2, 3.4, 3.6, 3.7; Corollary 3.5).
- **Elaboration:** on jack, `lake env lean R2QBlind.lean` → exit 0, **exactly 9 `sorry` warnings**,
  no other diagnostic. This is the Stage-2 gate.
- **Ambiguities the writer flagged:** degree read in difference form (declared), `R_{2,q}` as "degree
  at most 2" rather than exactly 2, `f_z` kept on the whole cube with dummy coordinates, and
  `Connected` vs `Preconnected` for the empty-vertex case. Every one is recorded in the file.

The interesting modelling choices, which drive the comparison: the blind writer defines the cube as
`Fin n → Fin q`, keeps functions real-valued, defines degree by vanishing third mixed differences, and
defines the interaction graph through the **ANOVA pair component** `BlindComp f {i,j} ≠ 0` — i.e. it
recovered the paper's own `f^{ij} ≠ 0` definition, not the Lean development's rectangle-difference
definition.

## Stage 3 — pairing table (built by the controller, from the paper's numbered results)

| row | paper result | blind decl | real declaration(s) |
|---|---|---|---|
| 1 | Theorem 2.1 (upper bound **and** "Consequently R_{2,q}=q+1 for q≥3") | `blind_1` | `R2Q.main_bound` (upper bound only) |
| 2 | Lemma 2.2 Restriction | `blind_2` | `restr_degle2` + `restr_d2` + `restr_adj_iff` + `restr_adj_mem` |
| 3 | Lemma 2.3 Sumsets (general m; two-set gap) | `blind_3` | `card_add_le` (m = 2 only) + `gap_eq_of_three` |
| 4 | Lemma 3.1 Links (decomposition, J⊆N(i), |J|≤2, support types) | `blind_4` | `link_additive` + `card_J_le_two` + `Jset_subset_adj` + `edge_gives_dep` + `support_single_coord` + `support_two_coord` + `link_constant_of_J_empty` |
| 5 | Lemma 3.2 Degree ≤ q | `blind_5` | `adj_card_le` (also `grel_degree_le`) |
| 6 | Lemma 3.4 Disjoint activity + common neighbour | `blind_6` | `disjoint_act` + `exists_common_neighbour` |
| 7 | Corollary 3.5 Connectivity | `blind_7` | `grel_connected_of_relevant` (also `grel_connected`) |
| 8 | Lemma 3.6 No induced P₄ | `blind_8` | `no_p4` + `no_p4_grel` |
| 9 | Lemma 3.7 Common neighbours ≤ 2 | `blind_9` | `common_adj_card_le` |

Definitions (paper Definition 2.4, Definition 3.3) were not paired as rows: they are inputs, and the
blind writer's `BlindGraph` / `BlindAct` are compared where the rows use them. `BlindGraph` is the
paper's ANOVA-component graph; `BlindAct` is the paper's activity set.

## Stage 4 — comparison

Comparator: Astra 6.2, given the blind file, the real types, and the pairing above; rules: statement
level, only unfolding / repackaging / specialisation / Mathlib; stop and record a DIFFERENCE if genuine
mathematics is needed. The comparison work file is `layers13-15/BlindCompare.lean`.

| row | R→B | B→R | classification | reason (comparator's) |
|---|---|---|---|---|
| 1 | DIFFERENCE | **proved** | WIDER (blind asserts more) | REAL: the second conjunct of `BlindIsR2` requires an attaining function for each `3 ≤ q`. `main_bound` has no such declaration. |
| 2 | DIFFERENCE | DIFFERENCE | DIFFERENT | REAL formulation difference: equality of `BlindComp` after restriction is not equality of rectangle differences `d2`; needs a component/difference identity. |
| 3 | DIFFERENCE | not attempted | WIDER in arity (blind) | REAL: all `m` from a binary bound needs iteration and an identification of the iterated sumset; the reverse is specialisation, but the real carriers were not both visible. |
| 4 | DIFFERENCE | DIFFERENCE | DIFFERENT | REAL: `BlindLinkPart` uses the paper's specified centred summands and `BlindLinkJ` tests those; `Jset` tests the link itself for dependence. Identifying them needs the decomposition and a normalization argument. |
| 5 | DIFFERENCE | DIFFERENCE | DIFFERENT | REAL: the two degree statements count different edge predicates; the alphabet equivalence does not send nonzero averaged pair components definitionally to existential nonzero rectangles. |
| 6 | DIFFERENCE | DIFFERENCE | DIFFERENT | REAL: activity transports pointwise, but the non-adjacency premise and common-neighbour conclusion need the edge bridge; `BlindStd` also gives global relevance. |
| 7 | DIFFERENCE | DIFFERENCE | DIFFERENT | ARTEFACT for the empty-vertex convention; REAL for the edge predicate; `grel_connected` is used in `main_bound` on the relevant subtype without global relevance. |
| 8 | DIFFERENCE | DIFFERENCE | DIFFERENT | REAL: the six adjacency/non-adjacency tests need the edge bridge; `no_p4_grel` is applied without global relevance. |
| 9 | DIFFERENCE | DIFFERENCE | DIFFERENT | REAL: identifying the two common-neighbour sets needs the edge theorem; `common_adj_card_le` is used without global relevance. |

### The one Lean-checked comparison

`layers13-15/BlindCompare.lean` (sha256 `c54152894c16b5088c34160a78ad1882406586be631867c88e9d147943229456`)
contains:

- the blind file's definitions, with each blind theorem restated as `def blind_K_stmt : Prop := …`
  (no `sorry` anywhere in this file);
- a transport `readReal` from `ℂ`-valued Boolean functions on `ZMod (m+1)` to `ℝ`-valued functions on
  `Fin (m+1)`, and proofs that it preserves Booleanity, degree (`read_deg`, using `d3` in place of the
  blind nested difference; `ring_nf` closes the mixed-difference reordering) and relevance;
- **`row1_BR`**: `blind_1_stmt` ⇒ `R2Q.nrel f ≤ max (q+1) 4`, proved for every `q ≥ 2`, every
  `ℂ`-valued Boolean `f` with `DegLE2`, with no assumption that all coordinates are relevant.

Gate: `lake env lean scratch/BlindCompare.lean` on jack → **exit 0**, `grep -E
'sorry|admit|native_decide|axiom'` → **0 hits**. The eight DIFFERENCE rows are documented in the file
as comments; the blind statements themselves are `def`s, not theorems, so no `sorry` survives.

## Findings

**F13-1 — Row 1 is genuinely wider: the paper's equality claim is not formalised.**
`blind_1` asserts both the upper bound and `BlindIsR2 q (q+1)` for `q ≥ 3` (existence of a function
with exactly `q+1` relevant variables). `R2Q.main_bound` is only
`nrel f ≤ max (q+1) 4`; the deposit contains no declaration for the selector, for `R_{2,q}`, or for
attainment. R→B therefore stops at the second conjunct, a **REAL** difference, not an artefact. The
paper's "Consequently R_{2,q}=q+1 for every q ≥ 3" is true and proved on paper (§1.1), but it is not
machine-checked.

**F13-2 — Rows 5–9 are blocked by a single definitional bridge: the prose graph is the ANOVA graph,
the Lean graph is the rectangle-difference graph.**
The blind writer recovered Definition 2.4 literally: an edge is `f^{ij} ≠ 0`, an averaged, centred
component. The Lean `Adj` is `∃ a b c d x, d2 f i j a b c d x ≠ 0`. Without the degree hypothesis these
differ: on `Z_2^3`, three-XOR has a nonzero rectangle difference in coordinates 1,2 but its ANOVA
pair component `f^{12}` is zero (the witness is in Layer 14, F5). Under `DegLE2` they agree, but the
agreement is a genuine mathematical lemma (the ANOVA/difference dictionary), not an unfolding step.
Astra therefore refused to close rows 5–9 by pretending the graphs are the same — correctly, under the
skill's rule. This is not a mismatch about the theorem's truth: it is the **unformalised interpretation
bridge** the paper itself invokes in §2.1 ("each use of `f^{ij}` is replaced by the difference-form
statement it implies"). No Lean lemma proves that replacement. This is the main layer-13 finding.

The difference itself is evidenced mathematically by the 3-XOR witness above; it cannot be proved as a
Lean theorem inside `R2Q` because the paper's side of the comparison — the ANOVA component `f^{ij}` —
is not a defined object in that development. That absence is exactly the gap, so the honest record is
"difference proved on paper, bridge absent from the code", not a forced equivalence.

**F13-3 — Row 2: the pair-component equality is not formalised; only an edge equivalence is.**
The paper's Lemma 2.2 says `(f_z)^{={i,j}} = f^{ij}` for all `i,j ∈ W`. The Lean has `restr_degle2`
(degree preserved), `restr_d2` (pointwise `d2` equality), `restr_adj_iff` (**edge** equivalence) and
`restr_adj_mem` (edges stay in `W`). Equality of components is nowhere stated, and the development has
no ANOVA components at all. Real is **narrower** than the prose. The proof only consumes adjacency, so
the theorem survives; the *statement* is not the paper's.

**F13-4 — Row 3: the general-`m` sumset bound is not formalised.**
`card_add_le` is the two-set Cauchy–Davenport inequality. The paper's Lemma 2.3 is for arbitrary `m`.
The paper's proof uses "apply to pairs one at a time", which is iteration; the Lean replaces the
three-term case with `no_three_sumset_three` (a different statement, in ℂ). The paper's general-`m`
claim is therefore **not** a formalised statement; its uses in §3 are covered by the replacement. This
is a real arity gap, benign for the theorem.

**F13-5 — Row 4: the mean-zero clause and the identification of `c` and `h_j` are not formalised.**
`link_additive` is a pure existential decomposition `link = c + Σ_j h'_j(x_j)`; it does not assert
`h_j` has mean zero, does not identify `c = f^{=i}(a) − f^{=i}(b)`, and sums over all `j` rather than
`j ≠ i`. The downstream results are recovered through `Dep`/`Jset` and `two_coord_values` (Layer 14,
F4), but the paper's literal Lemma 3.1 is **wider** than the Lean statement. A real gap, benign for
the theorem.

**F13-6 — Rows 5–9 themselves match once the bridge is accepted.**
Given the edge-predicate bridge, the degree bound, disjoint activity, connectivity, no-P₄ and
common-neighbour statements are the paper's statements (Layer 14 rows for `adj_card_le`,
`disjoint_act` + `exists_common_neighbour`, `grel_connected`, `no_p4`, `common_adj_card_le`). The only
qualifier is the paper's standing hypothesis that every variable is relevant: the Lean works on the
relevant subtype (`Grel`) and adds `Act`-nonemptiness where needed, which is equivalent under that
hypothesis and necessary without it (Layer 14, F6).

**F13-7 — Ambiguities, not differences.**
The blind writer's `Fin q`/`ZMod q` alphabet, `ℝ`/`ℂ` codomain, `Connected`/`Preconnected` convention
and the `f_z`-on-the-whole-cube encoding are artefacts of the prose-to-Lean translation, not
mathematical differences. They are recorded as `AMBIGUOUS` in the blind file and do not change any
verdict above.

## Bottom line

- 9 blind statements, 9 pairings, 9 verdict rows, all with named reasons.
- 1 row (row 1) is **wider** on the blind side because the paper's equality/attainment claim is not
  formalised.
- 3 rows (2, 3, 4) are **narrower** on the real side because a literal clause of the paper lemma was
  replaced by a difference-form or specialised statement.
- 5 rows (5–9) are **different at statement level, equivalent in mathematical content** once the
  paper's declared ANOVA→difference replacement is accepted; that replacement is not proved in Lean.
- The Lean comparison gate is green for the one row that needs no bridge (`row1_BR`), and the eight
  stopped rows are listed explicitly rather than forced into a match.

These map to the paper-text edits in `LAYER13_15_RECONCILIATION.md`.
