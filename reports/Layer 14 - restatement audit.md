# Layer 14 — independent restatement audit of the declarations the paper depends on

Paper: *Boolean degree-2 functions on the q-ary cube depend on at most q+1 variables for q ≥ 3,
formalised in Lean 4* (r2q), source `r2q.tex` at `4554fb6` (identical to the public `paper.tex`).
Audit date: 2026-12-02.

Auditor: **Claude Opus 5.5**, which wrote neither the Lean declarations (local Qwen3:32b) nor the
paper (Genspark), and saw only the paper text and the declaration types. The audit ran in two passes:
a first pass produced the full 41-row table and findings F1–F6; the output was cut by the model's token
budget in the middle of F6/F7. A focused second pass produced F8–F10 and the "paper sentences at risk"
section. F7 was cut mid-witness; the controller completed its last two lines from the auditor's own
argument and marked the completion. Verdicts below are the auditor's; two controller corrections are
marked **[controller]**.

Scope: the 41 declarations the paper's proof depends on — every definition used in the statements, the
headline theorem, and each lemma that carries a clause of the paper's numbered results. Internal helper
lemmas (`setC_setC`, `dz_const`, `trip_card_le`, …) are not listed: they carry no paper clause of their
own and are covered by the declaration that uses them.

## Table

`E` = EQUIVALENT; `E*` = EQUIVALENT only under the paper's standing hypothesis ("every variable is
relevant") or under `DegLE2`; `W` = WEAKER; `S` = STRONGER.

| declaration | paper claim | restatement | verdict | justification / witness |
|---|---|---|---|---|
| `IsBool` (+ `setC`, `d1`) | "f : Z_q^n → {0,1}"; x^{i←a}; first difference | f : (Z_q)^n → ℂ satisfies f(x) ∈ {0,1} for all x. `setC x i a` = x^{i←a}. `d1 f i a b x` = f(x^{i←a}) − f(x^{i←b}). | E | ℂ codomain is harmless: the values are forced into {0,1} ⊂ ℝ. |
| `DegLE2` | deg f ≤ 2 (Fourier reading, or "sum of ≤2-coordinate functions") | For all pairwise distinct i, j, k, all values a,b,c,d,e,g and all x, the third mixed difference of f in (i,j,k) vanishes. | E | The three readings coincide on a finite product (F1). Over ℂ vs ℝ makes no difference for a Boolean f. |
| `Relevant` | relevant variable | ∃ a, b, x with f(x^{i←a}) ≠ f(x^{i←b}). | E | Standard definition. |
| `Adj` | def:graph, edge iff f^{ij} ≠ 0 | ∃ a,b,c,d,x with d2 f i j a b c d x ≠ 0. | E* under `DegLE2` | Different definition. For general f the two differ; witness 3-XOR (F5). |
| `nrel` | "number of relevant variables" | #{i ∈ Fin n : Relevant f i}. | E | — |
| `main_bound` | thm:main | For q ≥ 2, every Boolean f with DegLE2 on (Z_q)^n has nrel f ≤ max(q+1, 4). | **W** | Carries only the first sentence of thm:main. "R_{2,q} = q+1" (the selector lower bound) is absent (F2). |
| `additive_of_no_mixed` | step in Links / disjoint / connectivity: "no pair term ⇒ additive" | If every second mixed difference over distinct i ≠ j vanishes, then ∃ c, h' with f(x) = c + Σ_i h'_i(x_i). No hypothesis on q. | E | Anchored expansion at 0. Holds for any q. |
| `card_add_le` | lem:sumset, part 1 | For nonempty finite A, B ⊂ ℝ: \|A\| + \|B\| − 1 ≤ \|A+B\|. | **W** | Only m = 2; the paper states general m (F3). ℕ-subtraction is safe by nonemptiness. |
| `gap_eq_of_three` | lem:sumset, part 2 | If x < y, r < s and \|{x,y} + {r,s}\| = 3, then y − x = s − r. | E | Matches the paper's second claim. |
| `link` | δ^i_{ab} | x ↦ f(x^{i←a}) − f(x^{i←b}), for all a, b. | E | a = b gives the zero link; harmless. |
| `link_additive` | lem:links, first sentence | Under DegLE2: ∃ c ∈ ℂ and h' : Fin n → Z_q → ℂ with link = c + Σ_j h'_j(x_j). | **W** | Pure existence. No c = f^{=i}(a) − f^{=i}(b), no h_j = f^{ij}(a,·) − f^{ij}(b,·), no mean zero (F4). |
| `Dep` / `Jset` | J = {j : h_j ≠ 0} | `Dep`: ∃ s, y with link(y^{j←s}) ≠ link(y). `Jset` = {j : Dep}. | E* under `DegLE2` | Under DegLE2, h_j ≠ 0 ⇔ h_j nonconstant ⇔ link depends on x_j. i ∉ Jset automatically (F5). |
| `card_J_le_two` | lem:links, \|J\| ≤ 2 | IsBool ∧ DegLE2 ⇒ \|Jset f i a b\| ≤ 2. | E | — |
| `Jset_subset_adj` | lem:links, J ⊆ N(i) | For every f (no Bool, no degree hypothesis), j ∈ Jset ⇒ Adj f i j. | **S** | Safe: Dep at j directly exhibits a nonzero d2 (F8). |
| `edge_gives_dep` | lem:links, last clause | For every f: Adj f i j ⇒ ∃ a ≠ b with Dep f i a b j. | **S** | Hypothesis-free; safe (F8). |
| `link_constant_of_J_empty` | lem:links (3) | Bool ∧ DegLE2 ∧ Jset = ∅ ⇒ link ≡ c with c ∈ {0, 1, −1}. | E | Constant 0 gives empty support; ±1 gives the whole cube. |
| `support_single_coord` | lem:links (1) | q ≥ 2, Bool, DegLE2, j ≠ i, Jset = {j} ⇒ ∃ nonempty S with link ≠ 0 ⇔ x_j ∈ S. | E | S = Z_q is allowed (whole cube), as the paper says. |
| `support_two_coord` | lem:links (2) | q ≥ 2, Bool, DegLE2, i, j, k distinct, Jset = {j,k} ⇒ ∃ nonconstant σ, τ : Z_q → Bool with link(x) ≠ 0 ⇔ σ(x_j) = τ(x_k). | E | Bool-valued σ, τ, matching the repaired prose. The docstring is wrong, the type is right (F10). |
| `two_coord_values` | proof of links (2): H_j = {p, p+γ}, γ = 1, c+p+r = −1 | For p, r : Z_q → ℂ both nonconstant with all c + p(s) + r(t) ∈ {−1,0,1}: ∃ l, ν and γ = ±1 with c + l + ν = −γ, p ∈ {l, l+γ}, r ∈ {ν, ν+γ}. | E | γ = −1 reduces to γ = 1 by relabelling; over ℂ differences are integers, no ordering needed. Mean zero is not used. |
| `sep_count_of_adj` | lem:degree: π_j separates ≥ q−1 pairs | For every f and q ≥ 2: Adj f i j ⇒ #{ordered (a,b) : Dep f i a b j} ≥ 2(q−1). | **S** | 2(q−1) ordered = q−1 unordered. Hypothesis-free; safe (F8). |
| `adj_card_le` | lem:degree | q ≥ 2, Bool, DegLE2 ⇒ #{j : Adj f i j} ≤ q. | E | Needs no relevance; irrelevant vertices are isolated. |
| `Act` | def:activity, first form | ∃ a, b with f(x^{i←a}) ≠ f(x^{i←b}). | E | — |
| `act_iff_link` | def:activity, second form | Act f i x ⇔ ∃ a, b with link_{ab}(x) ≠ 0. | E | a = b links vanish, so the union is over a ≠ b. |
| `act_congr` | "membership in Act_i depends only on x_{N(i)}" | DegLE2 and x, y agreeing on {j : Adj f i j} ⇒ (Act i x ⇔ Act i y). | E | — |
| `act_nonempty` | "Since i is relevant, Act_i ≠ ∅" | Relevant f i ⇒ ∃ x, Act f i x. | E | — |
| `disjoint_act` | lem:disjoint, clause 1 | Bool, DegLE2, u ≠ v, ¬Adj u v ⇒ no x has Act u x ∧ Act v x. | E | The paper's proof does not use relevance either. |
| `exists_common_neighbour` | lem:disjoint, clause 2 | Bool, DegLE2, u ≠ v, ¬Adj u v, **Act_u ≠ ∅, Act_v ≠ ∅** ⇒ ∃ w adjacent to both. | E* | The extra hypotheses are exactly relevance of u and v, and they are necessary (F6). |
| `Grel` | def:graph | SimpleGraph on the subtype {i : Relevant f i} with adjacency `Adj f`. | E* | Equals G when all variables are relevant; in general G minus isolated vertices (F6). |
| `grel_degree_le` | lem:degree | Degree in Grel ≤ q. | E | Neighbours of i are relevant, so Grel-degree = G-degree. |
| `grel_connected_of_relevant` | cor:connected | q ≥ 2, Bool, DegLE2, ∃ a relevant variable ⇒ Grel connected. | E* | Nonemptiness is Mathlib's convention for `Connected`. G on [n] is disconnected if a variable is irrelevant (F6). |
| `grel_common_neighbour` | lem:disjoint, clause 2 on G | In Grel, distinct non-adjacent u, v have a common Grel-neighbour. | E | Relevance is built into the subtype. |
| `no_p4` | lem:p4 | q ≥ 2, Bool, DegLE2, u, i, j, v distinct, ui, ij, jv edges, uj, uv, iv non-edges ⇒ False. | E | No relevance assumed, as the paper stresses. |
| `no_p4_grel` / `P4Free` | lem:p4 in the shape needed for Seinsche | No induced a–b–c–d path in Grel. | E | — |
| `seinsche` | Seinsche's theorem (cited) | V finite, \|V\| ≥ 2, G connected and P4-free ⇒ Gᶜ not connected. | E | Standard form. |
| `assembly` | final proof of thm:main (components of Ḡ) | V finite, \|V\| ≥ 2, G preconnected, P4-free, degrees ≤ q, non-adjacent pairs have ≤ 2 common neighbours ⇒ \|V\| ≤ max(q+1, 4). | E | Purely combinatorial; matches Cases 1 and 2. |
| `restr` | f_z of lem:restriction | x ↦ f(x on W, z off W), still on (Z_q)^n. | E | Equals f_z ∘ projection; coordinates outside W are dummy and irrelevant (F7). |
| `restr_degle2` | lem:restriction, deg f_z ≤ 2 | DegLE2 f ⇒ DegLE2 (restr f W z). | E | — |
| `restr_adj_iff` | lem:restriction, (f_z)^{ij} = f^{ij} for i, j ∈ W | DegLE2, i, j ∈ W ⇒ (Adj(restr) i j ⇔ Adj f i j). | **W** | Edge equivalence only, not equality of pair components (F7). |
| `restr_adj_mem` | "interaction graph of f_z is G[W]" | Adj(restr f W z) i j ⇒ i, j ∈ W. | E | Encoding artefact; with the previous row gives graph(restr) = G[W] plus isolated vertices. |
| `common_adj_card_le` | lem:common | q ≥ 2, Bool, DegLE2, a₁ ≠ a₂, ¬Adj ⇒ #{j : Adj a₁ j ∧ Adj a₂ j} ≤ 2. | E | — |
| `grid_meets_all` | lem:common Step 1: R_k meets every u-line and every v-line | g Bool, DegLE2; k, u, v distinct; N(k) ⊆ {u,v}; k ~ u; k ~ v ⇒ grid meets every u-line and every v-line. | E | The N(k) ⊆ {u,v} hypothesis is the paper's "keep a₁,a₂ free" repair (F9). |

**Counts:** 41 rows — 34 EQUIVALENT (of which 5 are `E*`: 3 under the relevance standing hypothesis,
2 under `DegLE2`), 4 WEAKER, 3 STRONGER, 0 OTHER, 0 NONSTANDARD.

The two non-equivalent directions that matter are `main_bound` (the attainment clause is absent) and
`restr_adj_iff` (edge equivalence instead of component equality). `card_add_le` and `link_additive` are
also literally weaker, but their paper uses are recovered elsewhere (F3, F4).

## Findings

**F1. Definition of degree (`DegLE2`).** On a finite product (q ≥ 1) the following are equivalent:
(i) all third mixed differences over distinct coordinates vanish; (ii) f is a sum of functions of at
most 2 coordinates; (iii) `f^{=S} = 0` for all |S| ≥ 3 in the Efron–Stein expansion; (iv) the Fourier
support has weight ≤ 2. Proof: (i)⇒(ii) via the anchored expansion; (ii)⇒(i) because each summand is
killed by a third difference; (ii)⇔(iii) because ES components of a ≤2-ary function are ≤2-ary;
(ii)⇔(iv) because characters of weight ≤ 2 span exactly the ≤2-ary functions. Using ℂ-valued
functions changes nothing for a Boolean f. The Fourier reading needs q ≥ 1; `main_bound` assumes q ≥ 2.
**Verdict: EQUIVALENT.** The equivalence is not formalised in the development; the paper states it in
§1.1 and §2.1 but `main_bound` takes `DegLE2` as a hypothesis.

**F2. `main_bound` is WEAKER than thm:main.** It proves `nrel f ≤ max(q+1,4)` only. Nothing in the
block formalises "Consequently R_{2,q} = q+1", the selector attaining the bound, or `R_{2,q}` itself.
The equality is true on paper (§1.1) but unformalised. **This is a paper-text issue**, not a proof gap:
the proof needs only the inequality.

**F3. `card_add_le` is WEAKER (m = 2 only).** The m-set bound follows by induction on m, since
A₁+…+A_{m−1} is finite and nonempty. The paper uses the general statement only through "pairs one at a
time"; `card_J_le_two` is proved directly, so the gap is harmless. The second sumset claim is carried
exactly by `gap_eq_of_three`.

**F4. `link_additive` is WEAKER: no mean zero, no identification of c and h_j.** The existential
decomposition is not unique: (c+1, h'_0−1) also works. So the statement cannot imply that h_j has mean
zero, nor the formulas for c and h_j. The paper's claim is true (zero marginals of f^{ij} give mean
zero). The paper uses mean zero only to get "h_j ≠ 0 ⇔ h_j nonconstant"; the Lean bypasses this by
defining J intrinsically via `Dep`, and `two_coord_values` does not need mean zero. Downstream is
unaffected; the literal sentence is not formally supported.

**F5. `Adj` and `Dep`/`Jset` match the paper only under `DegLE2`.** Witness that the definitions differ
in general: q = 2, n = 3, f = x₁ ⊕ x₂ ⊕ x₃ = (1 − Π_i(1 − 2x_i))/2. Its ES components are only ∅ and
{1,2,3}, so f^{12} = 0 and edge 12 is absent from the paper's G. But d2 f 1 2 0 1 0 1 (x₃ = 0) =
0 − 1 − 1 + 0 = −2 ≠ 0, so `Adj f 1 2` holds. Under degree ≤ 2, d2 f i j is the mixed difference of
f^{ij}, independent of x, and f^{ij} ≠ 0 iff some mixed difference is nonzero; the definitions agree.
**Verdict: EQUIVALENT under `DegLE2`.** This witness is also the reason Layer 13 cannot bridge the
prose graph to the Lean graph by unfolding.

**F6. Graph on [n] versus `Grel`, and the relevance hypothesis.** Witness that relevance is needed:
n = 2, q ≥ 2, f(x₁,x₂) = [x₂ = 0]. It is Boolean of degree 1, and x₁ is irrelevant. On [2], G has no
edges, so G is disconnected; moreover 1 and 2 are non-adjacent with no common neighbour. Hence
Lemma 3.4(2) and Corollary 3.5, read for G on [n], are false without the paper's standing hypothesis
"every one of the n variables is relevant". The Lean handles this by adding `Act`-nonemptiness to
`exists_common_neighbour` and by working on the relevant subtype in `Grel`. The passage is sound:
irrelevant vertices are isolated in G, every neighbour of a vertex is relevant, and degrees,
common-neighbour counts and induced P₄s in Grel coincide with those in G[relevant].

**F7. Restriction encoding (`restr`, `restr_degle2`, `restr_adj_iff`, `restr_adj_mem`).**
`restr f W z` is f_z ∘ π_W, with coordinates outside W made dummy; they are irrelevant and isolated.
The four rows give: degree preserved; every edge of the restriction lies in W; for i,j ∈ W and DegLE2,
i~j in the restriction iff i~j in f; hence graph(restr) = G[W] plus isolated dummies. This is the
graph-level part of Lemma 2.2. **What is missing:** the paper asserts equality of ANOVA components
`(f_z)^{={i,j}} = f^{ij}`; the development has no ANOVA components, so that statement cannot even be
written. The faithful difference form is
`∀ a b c d x y, d2 (restr f W z) i j a b c d x = d2 f i j a b c d y`, which follows in one line from
F5; the Lean states only the weaker edge equivalence. The proof is unaffected (every downstream use
consumes adjacency only). One further defect in the paper's wording: "for all i, j ∈ W" includes i = j,
where the identity is false even for degree ≤ 2 (witness: q = 2, f = [x₁ = x₂ = 1]; the restricted
one-coordinate component differs from the original one). **[controller]** The paper's intended reading
is i ≠ j; the statement should say so.

**F8. Hypothesis-free STRONGER rows.** `Jset_subset_adj`, `edge_gives_dep` and `sep_count_of_adj` omit
the paper's Bool and DegLE2 clauses, so each is strictly stronger. Under the paper's hypotheses each
clause follows by instantiating the lemma and discarding unused assumptions. They are proved theorems,
not axioms; `#print axioms main_bound` shows only the three standard axioms. `main_bound` and
`grid_meets_all` use them as proved lemmas, not as hypotheses, so they add no assumptions to either
signature.

**F9. `grid` / `grid_meets_all`.** "Meets every line" means: for every s there is t with (s,t) in the
grid, and for every t there is s with (s,t) in the grid, where the grid is {(s,t) : g(x[u←s,v←t]) ≠
g(x[u←0,v←0])}. This matches Lemma 3.7 Step 1, with one formal hypothesis the prose does not list:
`N(k) ⊆ {u,v}`. That is exactly the paper's "keep a₁,a₂ free" repair (Section 3.8, point 4): if k
interacts with no coordinate other than u and v, fixing every other coordinate loses none of k's
degree-2 dependence. The paper's Step 1 prose should name this restriction; without it the Lean
statement is more hypothesised than the text.

**F10. `support_two_coord` docstring vs type.** The type says `link x ≠ 0 ↔ σ(x_j) = τ(x_k)`, so the
support is {σ = τ}. The docstring says the link *vanishes* on {σ = τ}, the complement; that is
literally false for the σ, τ the theorem provides. Because the codomain is Bool, replacing τ by ¬τ
keeps it nonconstant and swaps the two sets, so the existential statements are equivalent, and only
the docstring needs fixing. The type matches Lemma 3.1(2) directly if the paper describes the support
as {σ = τ}; if the paper describes the zero set, it matches after τ ↦ ¬τ and the paper should say so.

## Paper sentences at risk

(a) **"It proves Theorem 2.1 as main_bound"** (§4.1) — *overstates formalisation*. Required
qualification: "main_bound proves the formal encoding of Theorem 2.1 (q ≥ 2, Boolean f, degree in
difference form); the attainment/equality clause is not formalised."

(b) **"the statement proved is Theorem 2.1"** (§1.2) — *overstates formalisation*. Same qualification.

(c) **"the second concludes exactly what the two-coordinate normal form of Lemma 3.1 asserts"** (§2.1)
— *imprecise*. It concludes the support form of Lemma 3.1(2), with σ, τ nonconstant; the h_j and c
description is not formalised. The support form equals the paper's after τ ↦ ¬τ if the paper states
the zero set.

(d) **Lemma 3.1: "h_j(t)=f^{ij}(a,t)−f^{ij}(b,t) has mean zero, and c=f^{=i}(a)−f^{=i}(b)"** —
*overstates formalisation*. Mean zero and the identification are not in `link_additive`; only the
support/dependence consequences are.

(e) **Lemma 2.3: "For finite nonempty A_1,…,A_m ⊂ ℝ, |A_1+…+A_m| ≥ 1+Σ(|A_k|−1)"** — *true but
imprecise relative to the code*. The paper says subsets of ℝ, so the statement is true; the Lean has
only m = 2 plus the ℂ-valued `no_three_sumset_three`. **[controller]** The auditor's parenthetical
about ℤ_q wraparound does not apply: the paper explicitly takes real sets. The required qualification
is only "the general-m form is proved on paper; the development formalises m = 2".

(f) **Lemma 2.2: "(f_z)^{={i,j}}=f^{ij} for all i,j in W"** — *imprecise and, for i = j, false*.
Required qualification: "for distinct i, j ∈ W; f of degree ≤ 2; z fixing the coordinates outside W;
f^{ij} the pairwise Efron–Stein component." The development formalises the edge-level consequence, not
the component equality.

(g) **Lemma 3.4: "If u ≠ v are not adjacent then Act_u ∩ Act_v = ∅, and N(u) ∩ N(v) ≠ ∅"** — *false
without the standing hypothesis*. The paper's §2 does state "every one of the n variables is relevant"
throughout; with it the statement is true. The Lean adds the equivalent `Act`-nonemptiness hypotheses.
Required qualification: make the standing hypothesis explicit at the lemma, or note that the Lean
hypotheses are its formal form.

(h) **"The whole proof of Theorem 2.1 is formalised in Lean 4"** (§1.2) — *overstates formalisation*.
The main theorem and every lemma statement it depends on are formalised with no sorry and standard
axioms; three helpers are proved in stronger hypothesis-free form. Not formalised: the h_j/c
description of Lemma 3.1, the general-m form of Lemma 2.3, the pair-component equality of Lemma 2.2,
and the attainment clause of Theorem 2.1.

## Bottom line

- 41 declarations audited, each restated from its actual type.
- 4 WEAKER, 3 STRONGER, 34 EQUIVALENT; no OTHER and no NONSTANDARD declaration.
- The five `E*` rows are equivalent only under the paper's standing relevance hypothesis or under
  `DegLE2`; the witnesses above show both hypotheses are necessary.
- Eight paper sentences need a qualification; none of the gaps breaks the proof of Theorem 2.1,
  because every downstream use consumes only the weaker consequence that is formalised.
