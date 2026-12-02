import R2Q.LinkSupport

/-!
# Stage C1: rows of the bivariate part and the `q − 1` counting lemma
-/

namespace R2Q

open Finset

variable {q n : ℕ}

/-- `s` and `t` have the same row up to an additive constant (this is paper's `π_j` equality). -/
def RowEq (f : Pt q n → ℂ) (i j : Fin n) (s t : ZMod q) : Prop :=
  ∀ (c d : ZMod q) (x : Pt q n), d2 f i j s t c d x = 0

/-- The centred row map: its fibres are the classes of `RowEq`. -/
def rowMap (f : Pt q n → ℂ) (i j : Fin n) (s : ZMod q) : Pt q n → ZMod q → ℂ :=
  fun y c => f (setC (setC y i s) j c) - f (setC (setC y i s) j 0)

lemma rowMap_eq_iff (f : Pt q n → ℂ) (i j : Fin n) (s t : ZMod q) :
    rowMap f i j s = rowMap f i j t ↔ RowEq f i j s t := by
  constructor
  · intro h c d x
    have hc := congrFun (congrFun h x) c
    have hd := congrFun (congrFun h x) d
    simp only [rowMap] at hc hd
    simp only [d2]
    linear_combination hc - hd
  · intro h
    funext y c
    have := h c 0 y
    simp only [d2] at this
    simp only [rowMap]
    linear_combination this

/-- Separation is exactly dependence of the link. -/
lemma dep_iff_not_rowEq (f : Pt q n → ℂ) (i j : Fin n) (s t : ZMod q) :
    Dep f i s t j ↔ ¬ RowEq f i j s t := by
  by_cases hij : i = j
  · subst hij
    constructor
    · rintro ⟨c, y, hne⟩
      exact absurd (link_indep_i f i s t y c) hne
    · intro h
      exact absurd (fun c d x => d2_self f i s t c d x) h
  · constructor
    · rintro ⟨c, y, hne⟩ hr
      apply hne
      have hl := link_diff f i j hij s t c (y j) y
      have hy : setC y j (y j) = y := by simp [setC]
      rw [hy, hr c (y j) y] at hl
      exact sub_eq_zero.mp hl
    · intro h
      simp only [RowEq, not_forall] at h
      obtain ⟨c, d, x, hne⟩ := h
      refine ⟨c, setC x j d, ?_⟩
      rw [setC_idem]
      intro heq
      apply hne
      rw [← link_diff f i j hij s t c d x, heq, sub_self]

open Classical in
/-- A nonconstant map separates at least `2 * (card α - 1)` ordered pairs. -/
lemma sep_pairs_ge {α β : Type*} [Fintype α] (π : α → β) (h : ∃ a a', π a ≠ π a') :
    2 * (Fintype.card α - 1) ≤
      ((univ : Finset (α × α)).filter (fun p => π p.1 ≠ π p.2)).card := by
  obtain ⟨a, a', haa⟩ := h
  set C : Finset α := univ.filter (fun x => π x = π a) with hC
  set C' : Finset α := univ.filter (fun x => ¬ π x = π a) with hC'
  have hsum : C.card + C'.card = Fintype.card α := by
    rw [hC, hC', Finset.card_filter_add_card_filter_not]
    rfl
  have hCpos : 1 ≤ C.card :=
    Finset.card_pos.mpr ⟨a, by simp [hC]⟩
  have hC'pos : 1 ≤ C'.card :=
    Finset.card_pos.mpr ⟨a', by simp [hC', Ne.symm haa]⟩
  have hdisj : Disjoint (C ×ˢ C') (C' ×ˢ C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, hC, hC', Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact h2.1 h1.1
  have hsub : C ×ˢ C' ∪ C' ×ˢ C ⊆
      (univ : Finset (α × α)).filter (fun p => π p.1 ≠ π p.2) := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_union, Finset.mem_product, hC, hC', Finset.mem_filter,
      Finset.mem_univ, true_and] at hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact fun e => h2 e.symm
    · rw [h2]; exact h1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product] at hcard
  have hmk : C.card + C'.card ≤ C.card * C'.card + 1 := by nlinarith
  have : C'.card * C.card = C.card * C'.card := Nat.mul_comm _ _
  omega

open Classical in
/-- A neighbour `j` of `i` separates at least `q − 1` ordered pairs of values. -/
lemma sep_count_of_adj {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (i j : Fin n)
    (hadj : Adj f i j) :
    haveI : NeZero q := ⟨by omega⟩
    2 * (q - 1) ≤ ((univ : Finset (ZMod q × ZMod q)).filter (fun p => Dep f i p.1 p.2 j)).card := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨s, t, _, hdep⟩ := edge_gives_dep f i j hadj
  have hne : rowMap f i j s ≠ rowMap f i j t := by
    rw [Ne, rowMap_eq_iff, ← dep_iff_not_rowEq]
    exact hdep
  have key := sep_pairs_ge (rowMap f i j) ⟨s, t, hne⟩
  rw [ZMod.card] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Ne, rowMap_eq_iff, dep_iff_not_rowEq]

end R2Q
