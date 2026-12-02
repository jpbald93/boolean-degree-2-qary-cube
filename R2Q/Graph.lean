import R2Q.Disjoint
import R2Q.DegreeBound

/-!
# Stage D3: the interaction graph as a Mathlib `SimpleGraph` on the relevant variables
-/

namespace R2Q

open Finset

/-- A self-loop is impossible: `d2 f i i a b c d x = 0` (`d2_self`). -/
lemma not_adj_self {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) : ¬ Adj f i i := by
  rintro ⟨a, b, c, d, x, hx⟩
  exact hx (d2_self f i a b c d x)

/-- The interaction graph, on the relevant variables. -/
noncomputable def Grel {q n : ℕ} (f : Pt q n → ℂ) : SimpleGraph {i : Fin n // Relevant f i} where
  Adj i j := R2Q.Adj f i.1 j.1
  symm := ⟨fun (i j : {i : Fin n // Relevant f i}) h => (adj_comm f i.1 j.1).mp h⟩
  loopless := ⟨fun (i : {i : Fin n // Relevant f i}) h => not_adj_self f i.1 h⟩

/-- The vertex type is finite (noncomputable: `Relevant` is not decidable). -/
noncomputable instance instFintypeRel {q n : ℕ} (f : Pt q n → ℂ) :
    Fintype {i : Fin n // Relevant f i} := Fintype.ofFinite _

/-- Adjacency is (classically) decidable, so `degree`/`neighborFinset` make sense. -/
noncomputable instance instDecRelGrel {q n : ℕ} (f : Pt q n → ℂ) : DecidableRel (Grel f).Adj :=
  Classical.decRel _

lemma grel_adj_iff {q n : ℕ} (f : Pt q n → ℂ) (i j : {i : Fin n // Relevant f i}) :
    (Grel f).Adj i j ↔ Adj f i.1 j.1 := Iff.rfl

/-- An endpoint of an edge is relevant. -/
lemma relevant_of_adj {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) (h : Adj f i j) :
    Relevant f i := by
  have hij : i ≠ j := by
    rintro rfl
    exact not_adj_self f i h
  obtain ⟨a, b, c, d, x, hx⟩ := h
  by_contra hrel
  simp only [Relevant, not_exists, ne_eq, not_not] at hrel
  apply hx
  have h1 := hrel a b (setC x j c)
  have h2 := hrel a b (setC x j d)
  rw [setC_setC hij.symm, setC_setC hij.symm] at h1 h2
  simp only [d2]
  rw [h1, h2]
  ring

/-- Degree in `Grel` is bounded by `q`. -/
lemma grel_degree_le {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (i : {i : Fin n // Relevant f i}) : (Grel f).degree i ≤ q := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans ?_ (adj_card_le hq f hb hd i.1)
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact hj
  · intro j _ k _ h
    exact Subtype.ext h

/-- Non-adjacent vertices of `Grel` have a common neighbour. -/
lemma grel_common_neighbour {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f)
    (hd : DegLE2 f) (u v : {i : Fin n // Relevant f i}) (hne : u ≠ v)
    (hnadj : ¬ (Grel f).Adj u v) : ∃ w, (Grel f).Adj u w ∧ (Grel f).Adj v w := by
  have huv : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
  obtain ⟨w, hu, hv⟩ := exists_common_neighbour f hb hd u.1 v.1 huv hnadj
    (act_nonempty f u.1 u.2) (act_nonempty f v.1 v.2)
  have hw : Relevant f w := relevant_of_adj f w u.1 ((adj_comm f u.1 w).mp hu)
  exact ⟨⟨w, hw⟩, hu, hv⟩

/-- **Stage D3 result.** The interaction graph on the relevant variables is (pre)connected.
Mathlib's `Connected` additionally demands `Nonempty`, which fails when `f` is constant;
see `grel_connected_of_relevant` for the `Connected` form. -/
theorem grel_connected {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f)
    (hd : DegLE2 f) : (Grel f).Preconnected := by
  intro u v
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl u
  by_cases hadj : (Grel f).Adj u v
  · exact hadj.reachable
  obtain ⟨w, huw, hvw⟩ := grel_common_neighbour hq f hb hd u v huv hadj
  exact huw.reachable.trans hvw.symm.reachable

/-- `Connected` form, given one relevant variable. -/
theorem grel_connected_of_relevant {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f)
    (hd : DegLE2 f) (h : ∃ i, Relevant f i) : (Grel f).Connected := by
  obtain ⟨i, hi⟩ := h
  have : Nonempty {i : Fin n // Relevant f i} := ⟨⟨i, hi⟩⟩
  exact ⟨grel_connected hq f hb hd⟩

/-- The constant-function caveat: with no relevant variable, `Grel f` is not `Connected`. -/
lemma grel_not_connected_of_irrelevant {q n : ℕ} (f : Pt q n → ℂ) (h : ∀ i, ¬ Relevant f i) :
    ¬ (Grel f).Connected := by
  intro hc
  obtain ⟨⟨i, hi⟩⟩ := hc.nonempty
  exact h i hi

end R2Q
