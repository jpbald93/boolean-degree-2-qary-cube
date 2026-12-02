import R2Q.SecLine
import R2Q.GridLines

namespace R2Q

open Finset

variable {q n : ℕ}

/-- An adjacency of `a₁` yields an activity point of `a₁` (as a nonzero link). -/
lemma exists_link_of_adj (f : Pt q n → ℂ) {a₁ u₀ : Fin n} (h : Adj f a₁ u₀) :
    ∃ (p : Pt q n) (a b : ZMod q), link f a₁ a b p ≠ 0 := by
  have hne : a₁ ≠ u₀ := fun e => not_adj_self f a₁ (e ▸ h)
  obtain ⟨a, b, c, d, x, hx⟩ := h
  by_contra hall
  push Not at hall
  apply hx
  have hc := hall (setC x u₀ c) a b
  have hd := hall (setC x u₀ d) a b
  simp only [link, d1, sub_eq_zero] at hc hd
  unfold d2
  rw [setC_setC hne, setC_setC hne, setC_setC hne, setC_setC hne, hc, hd]
  ring

open Classical in
/-- **Stage G3 result** (paper Lemma 3.7). Two non-adjacent vertices have at most two common
neighbours. -/
theorem common_adj_card_le {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (a₁ a₂ : Fin n) (hne : a₁ ≠ a₂) (hnadj : ¬ Adj f a₁ a₂) :
    (Finset.univ.filter (fun j => Adj f a₁ j ∧ Adj f a₂ j)).card ≤ 2 := by
  classical
  have : NeZero q := ⟨by omega⟩
  set C := Finset.univ.filter (fun j => Adj f a₁ j ∧ Adj f a₂ j) with hC
  by_contra hlt
  push Not at hlt
  -- step 1
  obtain ⟨u₀, hu₀⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have hu₀' := (Finset.mem_filter.mp hu₀).2.1
  obtain ⟨p, a, b, h⟩ := exists_link_of_adj f hu₀'
  -- step 2
  have hJ := card_J_le_two f hb hd a₁ a b
  obtain ⟨u, huC, huJ⟩ : ∃ u ∈ C, u ∉ Jset f a₁ a b := by
    by_contra hh
    push Not at hh
    have : C.card ≤ (Jset f a₁ a b).card := Finset.card_le_card hh
    omega
  -- step 3
  obtain ⟨v, hvC, hvu⟩ : ∃ v ∈ C, v ≠ u := by
    by_contra hh
    push Not at hh
    have : C ⊆ {u} := fun x hx => Finset.mem_singleton.mpr (hh x hx)
    have := Finset.card_le_card this
    simp at this
    omega
  have huv : u ≠ v := Ne.symm hvu
  obtain ⟨-, hu1, hu2⟩ := Finset.mem_filter.mp huC
  obtain ⟨-, hv1, hv2⟩ := Finset.mem_filter.mp hvC
  set W : Finset (Fin n) := {a₁, a₂, u, v} with hW
  set g := restr f W p with hg
  -- step 4
  have hline : uLine (p v) ⊆ grid g a₁ u v :=
    uLine_subset_grid_sec f hd p a₁ a₂ u v a b huv h huJ (notMem_Jset_of_not_adj f hnadj a b)
  -- step 5
  have ha₁W : a₁ ∈ W := by simp [hW]
  have ha₂W : a₂ ∈ W := by simp [hW]
  have huW : u ∈ W := by simp [hW]
  have hvW : v ∈ W := by simp [hW]
  have hku : a₂ ≠ u := fun e => not_adj_self f a₂ (by rw [e] at hu2 ⊢; exact hu2)
  have hkv : a₂ ≠ v := fun e => not_adj_self f a₂ (by rw [e] at hv2 ⊢; exact hv2)
  have hN : ∀ m : Fin n, Adj g a₂ m → m = u ∨ m = v := by
    intro m hm
    have hmW := (restr_adj_mem f W p hm).2
    simp only [hW, Finset.mem_insert, Finset.mem_singleton] at hmW
    rcases hmW with rfl | rfl | rfl | rfl
    · exact absurd ((adj_comm f _ _).mp ((restr_adj_iff f hd W p ha₂W ha₁W).mp hm)) hnadj
    · exact absurd hm (not_adj_self g _)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hgu : Adj g a₂ u := (restr_adj_iff f hd W p ha₂W huW).mpr hu2
  have hgv : Adj g a₂ v := (restr_adj_iff f hd W p ha₂W hvW).mpr hv2
  have hmeet := (grid_meets_all hq g (restr_isBool f hb W p) (restr_degle2 f hd W p)
    a₂ u v hku hkv huv hN hgu hgv).1
  -- step 6
  have hdisj := grid_disjoint_sec f hb hd p a₁ a₂ u v hne huv hnadj
  exact not_uLine_subset_of_meets hdisj hmeet (p v) hline

end R2Q
