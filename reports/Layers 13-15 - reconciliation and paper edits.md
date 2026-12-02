# Reconciliation — what the paper text must change after Layers 13–15

Paper: *Boolean degree-2 functions on the q-ary cube depend on at most q+1 variables for q ≥ 3,
formalised in Lean 4* (r2q), public source `paper.tex` at `4554fb6` (tag `v1.0.0`), identical to the
local `r2q.tex` (sha256 `23cdb2b2…`).
Audit date: 2026-12-02. Nothing here has been applied to the paper and nothing was pushed, re-tagged or
published: the version bump and the public update are Josh's call.

The layer reports are `LAYER13_BLIND_REFORMALIZATION.md`, `LAYER14_RESTATEMENT_AUDIT.md` and
`LAYER15_CLAIMS.md`; artifacts are in `layers13-15/`.

## A. Edits required by a false or contradictory statement

### A1. §5.3, comparison table, last row — **false**

Current (line 737):

```
formalisation & Lean~4, reported & none \\
```

The "this paper" cell says there is no formalisation. The abstract, §1.2, §2.1, §4.1, §4.3 and the
`v1.0.0` repository all assert the opposite; `R2Q.main_bound` is in the released tree and the PDF's own
§4.1 prints its build and axiom results. This is the one sentence in the prior-art section that the
code outright refutes.

Replace the row with:

```
formalisation & Lean~4, reported & Lean~4, this paper (\texttt{main\_bound}) \\
```

### A2. §4.1 and §6 — **now false (outdated) after this audit**

§4.1, lines 489–490:

> What was not run at the pin: no tamper or mutation suite, and no blind re-statement of Section~3 by
> a model that wrote neither the proof nor this paper.

§6, lines 783–786:

> Beyond the kernel check there is no automated audit of the correspondence between the prose of
> Section~3 and the Lean statements … and no blind re-statement of the proof has been done at the time
> of writing.

Both sentences were true at release. They are no longer true: the blind re-statement and comparison,
the restatement audit and the claim-by-claim literature audit have now been run on this exact source.
The paper must distinguish the release-time state from the post-release audit. Suggested replacement
for §4.1:

> At the `v1.0.0` pin the development carried the kernel check, the axiom print, a byte-identity check
> and the name/line anchors of §2.1; no tamper or mutation suite was run. After the release, three
> further audits were run on the same source: a blind re-statement of §2–§3 by a model that wrote
> neither the proof nor the paper, with a bidirectional comparison of the nine numbered results
> (Layer 13); an independent restatement audit of the forty-one declarations the proof depends on
> (Layer 14); and a claim-by-claim comparison with Xiu (2026), Valyuzhenich (2026) and the cited
> classification literature (Layer 15). Their reports are in the paper folder; the comparison closes
> in Lean for the one row that needs no definitional bridge and records the remaining definitional
> differences explicitly.

And §6 should read "no tamper or mutation suite has been run" and refer to the three layer reports,
dropping "no blind re-statement … has been done".

### A3. §1.2 and §4.1 — **overstate what is formalised**

§1.2, lines 108–111:

> The whole proof of Theorem 2.1 is formalised in Lean 4 … and the statement proved is Theorem 2.1.

§4.1, line 466:

> It proves Theorem 2.1 as `main_bound`.

`main_bound` proves the inequality `nrel f ≤ max(q+1,4)` for the difference-form degree hypothesis.
It does not formalise the attainment/equality clause "Consequently R_{2,q}=q+1 for q≥3" (§1.1), the
selector, or `R_{2,q}` (Layer 13 row 1; Layer 14 F2). It also takes the junta/difference reading of
degree as a hypothesis; the equivalence with the Fourier reading is asserted in §1.1 but not proved in
Lean (Layer 14 F1).

Replace with:

> §1.2: "The proof of the upper bound in Theorem 2.1 is formalised in Lean 4 …, with degree taken in
> its difference (junta) form; the attainment clause and the Fourier-to-junta equivalence are stated
> on paper, not formalised."
>
> §4.1: "It proves the upper bound of Theorem 2.1, `nrel f ≤ max(q+1,4)`, as `main_bound`, with degree
> in the difference form of §2.1."

## B. Edits required by statement-level gaps found in Layers 13–14

### B1. §2.1 — the ANOVA→difference bridge is not formalised

The paper says (lines 219–228) that each use of `f^{ij}` "is replaced by the difference-form statement
it implies" and that "neither change weakens a statement". That is mathematically right, but the
replacement is not a Lean theorem: the prose graph has edges `f^{ij} ≠ 0` (ANOVA components), the Lean
graph has edges `∃ d2 ≠ 0` (rectangle differences). Without the degree hypothesis they differ (Layer 14
F5, three-XOR witness); under it they agree, but the agreement is a standard ANOVA lemma that the
development does not contain. Layer 13 rows 5–9 are blocked on exactly this bridge.

Add one sentence to §2.1:

> "The identification of the two edge predicates — an ANOVA pair component is nonzero exactly when
> some rectangle difference is nonzero — is used throughout but is not itself formalised; the Lean
> graph is the rectangle-difference graph."

If the paper is re-released with a larger formalisation, the cleanest fix is to add that bridge lemma
to `R2Q/` rather than to qualify the prose.

### B2. §3.1, Lemma 3.1 — the mean-zero and `c`, `h_j` clauses are not formalised

Current (line 240): "δ^i_{ab}(x)=c+Σ_{j≠i} h_j(x_j), where h_j(t)=f^{ij}(a,t)−f^{ij}(b,t) has mean
zero, and c=f^{={i}}(a)−f^{={i}}(b)."

`link_additive` gives only an existential decomposition `link = c + Σ_j h'_j(x_j)`, with no mean-zero
clause and no identification of the summands (Layer 14 F4). Add to §2.1's translation paragraph:

> "The Lean link lemma states the existential decomposition only; the mean-zero property of h_j and
> the identification of c and h_j are used on paper but are not part of the formal statement; the
> downstream results use only the dependence of the link on J."

### B3. §3.2, Lemma 2.2 (restriction) — the pair-component equality is not formalised

Current: "(f_z)^{={i,j}}=f^{ij} for all i,j∈W."

The development has no ANOVA components; it proves degree preservation, pointwise `d2` equality, and
edge equivalence (`restr_adj_iff`) — the last is strictly weaker than component equality (Layer 14 F7).
Also, "for all i,j" should be "for distinct i,j": at i=j the identity is false even for degree ≤ 2
(witness in Layer 14 F7).

Replace "for all i,j∈W" by "for all distinct i,j∈W", and add to §2.1:

> "The formal restriction lemma proves the edge-level consequence of this identity (restriction
> preserves adjacency inside W) and degree preservation; equality of the pair components is not
> formalised."

### B4. §2.3, Lemma 2.3 — the general-`m` sumset bound is not formalised

The paper states the bound for arbitrary finite nonempty `A_1,…,A_m ⊂ ℝ`. The development proves the
two-set Cauchy–Davenport inequality `card_add_le`, and replaces the three-set step by
`no_three_sumset_three` over ℂ (Layer 14 F3; §2.1 already discloses the replacement). Add "(the
development formalises the two-set case; the general-m statement is used on paper through its two- and
three-set instances)" after the lemma, or in §2.1.

### B5. §3.6, Lemma 3.4 — the standing relevance hypothesis should be explicit at the lemma

With every variable relevant (the paper's §2 standing hypothesis) the lemma is true. Without it, it is
false: f(x₁,x₂) = [x₂=0], q≥2, has 1 and 2 non-adjacent with no common neighbour (Layer 14 F6). The
Lean adds `Act`-nonemptiness to `exists_common_neighbour`, which is exactly relevance. Add "(here and
below, all variables are relevant by the standing hypothesis of §2)" at Lemma 3.4, or in the §2
paragraph.

## C. Factual/wording edits from Layer 15

### C1. §5.2 — the MTV construction list is one number short

Current (line 710): "the constructions have 2, 3, 3, 4, and between 3 and q/2+1 essential positions".

MTV Table 3 (p. 13) has fixed counts A=2, B=3, C=3, **D=3**, alphabet lifting=4, and the range
3 ≤ · ≤ q/2+1 for permutation switching. Replace "2, 3, 3, 4" with "2, 3, 3, 3, 4".

### C2. §5.3 — "published" for a preprint

Current (line 717): "In October 2026 the bound … was published".

Xiu's item is a Hexagon preprint (v1 17 Oct 2026, v2 19 Oct 2026), and the paper itself calls it a
preprint in §5.3/§5.4. Replace "was published" with "was posted (Hexagon preprint, 17 and 19 October
2026)".

### C3. §4.2/§4.3 — "one command reproduces every number" is not true for the q=4 sample

Current (§4.2, lines 494–495): "The package code/, deposited with the paper, reproduces every number
of Section 4 with one command, python3 check_all.py". §4.3 repeats it ("Every table of Section 4 is
produced by code/check_all.py, which calls the individual scripts of Section 4.6 in turn").

`check_all.py` calls `build.py`, `check_b3.py`, `search.py`, `search6.py`, `interp2.py`, `graphs.py`
and `feas.py`; it does **not** call `sample_graphs.py`, so the q=4 row of the §4.6 table (four K₁,₄
stars) is not produced by the one command. Either add the step to `check_all.py` (one line; it prints
the four stars) or qualify the sentence: "every number of Section 4 except the q=4 sample, which is
the separate command `python3 sample_graphs.py 4 5 4 300`". The rest of the table does reproduce: a
clean re-run on 2026-12-02 (see §D) printed every other number exactly.

## D. Checks that pass and need no edit

Verified on 2026-12-02 against the released tree and repo:

- `lake build` → 8,730 jobs, exit 0; `#print axioms R2Q.main_bound` → `[propext, Classical.choice,
  Quot.sound]`; 23 modules / 2,405 lines; Mathlib `0df444a360ea…`; `lean/SHA256SUMS` 24/24 against
  the built tree; public tag `v1.0.0` → commit `4554fb6`, release asset `paper.pdf`.
- `code/SHA256SUMS` hashes to the value printed in §4.2/§4.3 (`930e5f86…`); 17 listed files.
- §5.1 table values and floors recompute exactly from the two Valyuzhenich formulas; the `q≥9`
  threshold recomputes from `4(q²+4q+1) < (q−1)³`; the `q=3,d=3` figures 30 and 13 follow from the
  quoted formulas.
- §5.2's `max(4,q/2+1)` attribution is exact for Valyuzhenich 2026d p. 2 (the PDF shows the fraction;
  `pdftotext` mis-orders it to "2q+1", which is itself the extraction hazard §3.8 describes).
- The Xiu priority/structure/formalisation claims match the v2 preprint and its version history.

The Python enumeration was re-run from the deposited `code/` on 2026-12-02 (Python 3.12.3, NumPy
2.5.5, OR-Tools 9.15.6755; `/tmp/r2qvenv`), `python3 check_all.py`, **exit 0**, ~17.7 min. It printed:
|B_n| = 8, 512, 15 914, 67 742, 184 652, 402 428; a_k = 2, 6, 498, 14 400, 7 128, 0, 0; the
relevant-count distributions [2,24,2988,57600,7128] on Z₃⁴ and [2,30,4980,144000,35640,0] on Z₃⁵;
|B₃| meet-in-the-middle = 15 914; CP-SAT INFEASIBLE at n = 5 and n = 6; 5 184 stars and 1 944
four-cycles among the 7 128 functions. Every number in §4.2 and §4.5 is reproduced. The q=4 sample is
the one exception to the one-command claim (C3); `sample_graphs.py` itself is present and was not
re-run for this audit.

## E. Order of work if Josh decides to re-release

1. Apply A1 (the table cell) and A2 (the layer record) first: those are the statements that are false
   as printed.
2. Apply A3 and B1–B5: they qualify what the formalisation covers; they are required for the paper to
   be accurate about its own code.
3. Apply C1–C2: factual/wording.
4. Rebuild the PDF and the deposit, and include the three layer reports in the deposit's `reports/`
   directory (they are in the paper folder now, not in the public repo).
5. Only then re-tag and re-publish; this document does none of that.
