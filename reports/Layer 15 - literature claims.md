# Layer 15 — claim-by-claim comparison with the source literature

Paper: *Boolean degree-2 functions on the q-ary cube depend on at most q+1 variables for q ≥ 3,
formalised in Lean 4* (r2q), source `r2q.tex`, public commit `4554fb6` (tag `v1.0.0`).
Audit date: 2026-12-02. Auditor: Genspark, from the PDFs/preprints themselves (no secondary summaries).

Sources read (versions pinned by the files downloaded on 2026-12-02):

- **Xiu** — Y. Xiu, *The Exact Junta Bound for Degree-Two Boolean Functions on q-ary Hamming Cubes*,
  Hexagon `hexagon:2610.00301`, v2 PDF (`https://hexagonmath.org/pdf/2610.00301v2`), 8 pp.;
  version history on `https://hexagonmath.org/2610.00301` (v1 submitted 17 Oct 2026, v2 19 Oct 2026).
- **Valyuzhenich 2026d** — A. Valyuzhenich, *An upper bound on the number of relevant variables for
  Boolean functions on the Hamming graph*, Discrete Math. 349 (2026) 114745; arXiv:2404.10418v1
  (16 Apr 2024), 8 pp.
- **Valyuzhenich 2026p** — A. Valyuzhenich, *An upper bound on the number of relevant variables in a
  bounded degree Boolean function on the Hamming graph*, arXiv:2609.12540v1 (11 Sep 2026), 12 pp.
- **MogVal** — I. Mogilnykh, A. Valyuzhenich, *Equitable 2-partitions of the Hamming graphs with the
  second eigenvalue*, Discrete Math. 343 (2020) 112039; arXiv:1903.12333v1, 16 pp.
- **MTV** — I. Mogilnykh, A. Taranenko, K. Vorob'ev, *Completely regular codes with covering radius 1
  and the second eigenvalue in 3-dimensional Hamming graphs*, arXiv:2403.02702v1 (5 Mar 2024), 16 pp.

Page numbers are the printed page numbers of the PDFs. Quotes are verbatim; a bracketed ellipsis
marks omitted words. Fractions that a text extractor flattens are given here as they appear in the
PDF image, and the extraction behaviour is itself used as evidence in row L15-13.

## Claim table

| # | Paper claim (locus) | Source quote | Verdict |
|---|---|---|---|
| L15-01 | `R_{2,q} = max(4, q+1)` for every `q ≥ 2` is Xiu's theorem; the paper claims no priority (Abstract; §1.3; §5.3). | Xiu, Theorem 1.2, p. 1: "For every integer q ≥ 2, every n ≥ 0, and every Boolean function f : [q]ⁿ → {0,1} of degree at most two, \|Rel(f)\| ≤ max{4, q + 1}." p. 2: "For every q ≥ 2, equality is attained … Thus R_{2,q} = max{4, q + 1}. (1)" | **MATCH** |
| L15-02 | Xiu proves a stronger structure theorem: a function with more than four relevant variables has a selector coordinate, after which at most one further coordinate matters (§1.3; §5.3). | Xiu, Theorem 1.3, p. 2: "Let A be a finite nonempty alphabet, and let f : Aⁿ → {0,1} have degree at most two. If \|Rel(f)\| > 4, there exists a coordinate i such that, for each a ∈ A, the section f\|_{x_i=a} depends on at most one coordinate other than i." | **MATCH** |
| L15-03 | Xiu's exact bound and selector theorem carry a Lean 4 formalisation with standard axioms (Abstract; §5.3 table). | Xiu, Abstract, p. 1: "The exact bound and selector theorem have been formalized in Lean 4, with transitive dependencies using only the standard axioms of Lean and mathlib." | **MATCH** |
| L15-04 | Xiu's preprint: first version 17 October 2026, second 19 October 2026 (§5.3). | Hexagon version history, `https://hexagonmath.org/2610.00301`: v1 — "Submitted … Oct 17, 2026"; v2 — "Submitted as a new version … Current … Oct 19, 2026". | **MATCH** |
| L15-05 | "Degree" has two readings: Fourier support, and "a finite sum of real-valued functions each of which depends on at most d coordinates"; they agree (§1.1). | Xiu, Definition 1.1, p. 1: "A real-valued function has degree at most d if it is a finite sum of real-valued functions, each depending on at most d coordinates." Same page: "For a cyclic alphabet, this degree is the maximum support size of a nonzero Fourier character." | **MATCH** |
| L15-06 | For `q = 2`: `R_{d,2} ≤ d·2^{d−1}` (Nisan–Szegedy), then `6.614·2^d` (Chiarelli–Hatami–Saks) and `4.394·2^d` (Wellens) (§5.1). | Valyuzhenich 2026p, p. 1: "In 1994, Nisan and Szegedy [6] proved that R_{d,2} ≤ d·2^{d−1}. In 2020, Chiarelli, Hatami and Saks [3] improved this bound to 6.614·2^d. In 2022, Wellens [9] further improved it to 4.394·2^d." Also Valyuzhenich 2026d, p. 2, same three constants. | **MATCH** |
| L15-07 | `V_1(q) = q³/(2(q−1))` is Valyuzhenich 2026d at `d = 2` (§5.1). | Valyuzhenich 2026d, Abstract, p. 1: "we prove that any Boolean function of degree d on ℤ_qⁿ, q ≥ 3, has at most dq^{d+1}/(4(q−1)) relevant variables." At d = 2 this is 2q³/(4(q−1)) = q³/(2(q−1)). | **MATCH (derived)** |
| L15-08 | `V_2(q) = 2q³(q²+4q+1)/(q−1)⁴` is Valyuzhenich 2026p at `d = 2`, and is `≈ 2q` (§5.1). | Valyuzhenich 2026p, Abstract, p. 1: "any Boolean function of degree d on ℤ_qⁿ, q ≥ 3, has at most m_q q^d relevant variables, where m_q = 2q(q²+4q+1)/(q−1)⁴." At d = 2: q²·m_q = 2q³(q²+4q+1)/(q−1)⁴; m_q q^d = 2q^{d−1}(1+O(1/q)), which is 2q at d = 2. | **MATCH (derived)** |
| L15-09 | `V_2 < V_1` exactly when `4(q²+4q+1) < (q−1)³`, i.e. for `q ≥ 9`; the published bound at `d = 2` is `min(V_1,V_2)` (§5.1, table). | Arithmetic on the two source formulas: `V_2/V_1 = 4(q²+4q+1)/(q−1)³`; at q = 8 the left side is 388 > 343, at q = 9 it is 472 < 512, and (q−1)³ − 4(q²+4q+1) is increasing for q ≥ 1. The table's entries (6.75, 10.67, 15.62, 36.57, 42.00, 45.56) recompute exactly from the formulas. | **MATCH (arithmetic rechecked)** |
| L15-10 | Mogilnykh–Valyuzhenich show that spectrum-`{0,2}` Boolean functions have at most `max(4, q/2+1)` relevant variables; the statement is in the introduction of Valyuzhenich's 2026 paper (§5.2). | Valyuzhenich 2026d, p. 2: "Boolean functions of degree 2 on ℤ_qⁿ whose spectrum is {0,2} were studied in [11,12]. In particular, Mogilnykh and Valyuzhenich [11] showed that such functions have at most max(4, q/2 + 1) relevant variables." | **MATCH** (provenance note below) |
| L15-11 | That bound is smaller than `q+1` for `q ≥ 4` and equal to it at `q = 3` (§5.2). | Arithmetic: max(4, q/2+1) ≤ q+1 always, with equality at q = 3 since max(4, 2.5) = 4 = q+1; for q = 4, max(4,3) = 4 < 5, and q/2+1 < q+1 for every q > 0. | **MATCH** |
| L15-12 | MTV's table "lists the number of essential positions of each construction: 2, 3, 3, 4, and between 3 and q/2+1 for the permutation-switching construction" (§5.2). | MTV, p. 2: "The obtained code has from 3 to q/2 + 1 essential positions". Table 3, p. 13: "The number of essential positions — A: 2; B: 3; C: 3; D: 3; Permutation switching: 3 ≤ · ≤ q/2+1; Alphabet lifting: 4." | **PARTIAL** — the range is exact, but the list "2, 3, 3, 4" omits the fourth fixed construction (D = 3); the table's fixed entries are 2, 3, 3, 3, 4. |
| L15-13 | "The entry q/2+1 is the one a reader of the PDF can mistake for q²+1 (the / is easy to lose in an extract)" (§5.2, §3.8). | Reproduced here: `pdftotext -layout 2403.02702.pdf` prints the p. 2 sentence as "at most max(4, 2q + 1)" (the fraction is mis-ordered) and Table 3 as "3 ≤ · ≤ q2 + 1"; the rendered PDF clearly shows q/2+1 (p. 2 image and Table 3 image). The paper's warning is exactly right, including the failure mode. | **MATCH (reproduced)** |
| L15-14 | The lower bound `R_{d,q} ≥ (q^d−1)/(q−1)` is the q-ary decision-tree construction, and at `d = 2` it is the selector (§5.1, §1.1). | Valyuzhenich 2026p, p. 1: "We also note that there is a trivial lower bound R_{d,q} ≥ (q^d−1)/(q−1). Indeed, using a q-ary generalization of binary decision trees, it is easy to construct a Boolean function of degree d with ∑_{i=0}^{d−1} q^i relevant variables." Xiu, p. 2: "The addressor construction giving R_{2,q} ≥ q+1 is also recorded in [4]." | **MATCH** |
| L15-15 | At `q = 3`, `d = 3` the best published bound is 30, against the lower bound 13; the gap is untouched (§1.3, §6). | Upper: Valyuzhenich 2026d, p. 1 formula dq^{d+1}/(4(q−1)); at q = 3, d = 3 this is 3·3⁴/8 = 30.375, whose integer form ("at most", integer count) is 30. Lower: Valyuzhenich 2026p, p. 1, (3³−1)/(3−1) = 13. The improved small-q constants of 2026p give 2.854·3³ ≈ 77 at q = 3, so they do not improve 30. | **MATCH (derived)** |
| L15-16 | "In October 2026 the bound … was published, with a stronger structure theorem and a Lean 4 formalisation" (§5.3). | Hexagon version history: v1 Oct 17 2026, v2 Oct 19 2026; Abstract: "The exact bound and selector theorem have been formalized in Lean 4". | **MATCH**, with a wording caveat: the venue is a preprint server (Hexagon), not a journal; the paper elsewhere calls it a "preprint" (§5.3, §5.4). |
| L15-17 | The overlap is total as regards the result; the paper gives an independent proof and an independent enumeration, and claims no priority (§Abstract, §5.3, §5.4). | Xiu, Theorems 1.2–1.3, pp. 1–2, as quoted in L15-01/L15-02. Xiu's abstract: "Our contribution is the exact unrestricted degree-two bound and the selector alternative." | **MATCH** |
| L15-18 | (Cross-check inside the paper, not a literature claim) The §5.3 comparison table lists this paper's formalisation as "none". | The same paper's Abstract ("The proof of the bound is formalised in Lean 4"), §1.2, §2.1 and §4.1 (`main_bound`, 8,730 jobs, axiom print) all assert the opposite; the public repo at `v1.0.0` contains the tree. | **CONTRADICTION** — stale table cell; must be corrected. |

## Findings (anything not a clean MATCH)

1. **L15-12 — MTV's construction list is one number short.** The paper's "2, 3, 3, 4" drops the
   `D = 3` column of Table 3 (p. 13). The correct fixed column counts are `2, 3, 3, 3, 4`, plus the
   range `3 ≤ · ≤ q/2+1` for permutation switching. The mathematical conclusion is unaffected; the
   sentence is a factual list and is wrong as printed. **Paper edit required.**

2. **L15-18 — the false "formalisation: none" cell.** §5.3's Xiu-vs-this-paper table still says the
   present paper has no formalisation. That is contradicted by the abstract, §1.2, §2.1, §4.1, §4.3
   and the v1.0.0 repository. This is the one sentence in the prior-art section that the code
   outright refutes. **Paper edit required.**

3. **L15-16 — "published" for a preprint.** Xiu's item is a Hexagon preprint (versioned 17/19 Oct
   2026), not a journal article. The paper's own §5.3 heading says "prior proof" and §5.4 calls it a
   preprint, so the word "published" is internally inconsistent. Recommend "posted (Hexagon preprint,
   17 and 19 October 2026)". **Paper edit recommended (wording).**

4. **L15-10 — provenance note, not an error.** The bound `max(4, q/2+1)` is quoted by Valyuzhenich
   2026d (p. 2) as Mogilnykh–Valyuzhenich's result. The MogVal preprint itself proves the
   classification (Theorem 5, p. 12: reduction to H(2,q)/H(3,q) plus two constructions) and does not
   print the numerical bound in the text we read; the numerical count is visible in MTV's Table 3.
   The paper's citation is therefore correct as a citation-of-record, but a reader who opens MogVal
   for the number will not find it there. Optional: cite Valyuzhenich 2026d for the sentence, and
   MogVal for the classification.

5. **L15-13 — extraction hazard confirmed.** Our own `pdftotext` run on MTV produced both
   "max(4, 2q + 1)" and "q2 + 1" from the same `q/2+1`, exactly the mis-read §3.8 records. This is
   evidence *for* the paper's repair, not against it.

## Consequence for the paper

Only L15-12 and L15-18 require text changes; L15-16 is a recommended wording fix. All mathematical
and priority claims about Xiu, both Valyuzhenich papers, Mogilnykh–Valyuzhenich and MTV are
supported by the exact quotes above. See `LAYER13_15_RECONCILIATION.md` for the consolidated edit list.
