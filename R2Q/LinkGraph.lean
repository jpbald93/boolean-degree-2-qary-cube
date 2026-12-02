import R2Q.Defs
import R2Q.LinkAdditive
import R2Q.LinkBound

/-!
# Stage B3a: `J` sits inside the neighbourhood; edges produce separating pairs
-/

namespace R2Q

/-- `d2` is symmetric in its two coordinates. -/
lemma d2_comm {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) (a b c d : ZMod q) (x : Pt q n) :
    d2 f i j a b c d x = d2 f j i c d a b x := by
  by_cases hij : i = j
  · subst hij
    simp only [d2, setC_idem]
    ring
  · simp only [d2, setC_setC hij]
    ring

/-- `d2` on a coordinate pair `i = j` vanishes. -/
lemma d2_self {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b c d : ZMod q) (x : Pt q n) :
    d2 f i i a b c d x = 0 := by
  simp only [d2, setC_idem]
  ring

/-- `d2` with equal first pair vanishes. -/
lemma d2_eq_left {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) (a c d : ZMod q) (x : Pt q n) :
    d2 f i j a a c d x = 0 := by
  simp only [d2]
  ring

/-- The increment of a link in coordinate `j ≠ i` is a second mixed difference. -/
lemma link_diff {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) (hij : i ≠ j) (a b s t : ZMod q)
    (x : Pt q n) :
    link f i a b (setC x j s) - link f i a b (setC x j t) = d2 f i j a b s t x := by
  simp only [link, d1, d2, setC_setC hij]
  ring

/-- A coordinate the link depends on is adjacent to `i`. -/
lemma dep_adj {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) (a b : ZMod q) (h : Dep f i a b j) :
    Adj f i j := by
  obtain ⟨s, y, hne⟩ := h
  by_cases hij : i = j
  · subst hij
    exact absurd (link_indep_i f i a b y s) hne
  · refine ⟨a, b, s, y j, y, ?_⟩
    rw [← link_diff f i j hij a b s (y j) y]
    have hy : setC y j (y j) = y := by simp [setC]
    rw [hy]
    exact sub_ne_zero.mpr hne

/-- Every member of `J` is a neighbour of `i`. -/
lemma Jset_subset_adj {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) :
    ∀ j ∈ Jset f i a b, Adj f i j := by
  intro j hj
  classical
  simp only [Jset, Finset.mem_filter] at hj
  exact dep_adj f i j a b (by convert hj.2)

/-- An edge produces a pair of values the link separates, i.e. a member of `J`. -/
lemma edge_gives_dep {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) (h : Adj f i j) :
    ∃ a b : ZMod q, a ≠ b ∧ Dep f i a b j := by
  obtain ⟨a, b, c, d, x, hne⟩ := h
  by_cases hij : i = j
  · subst hij
    exact absurd (d2_self f i a b c d x) hne
  · refine ⟨a, b, ?_, c, setC x j d, ?_⟩
    · rintro rfl
      exact hne (d2_eq_left f i j a c d x)
    · rw [setC_idem]
      intro heq
      apply hne
      rw [← link_diff f i j hij a b c d x, heq, sub_self]

/-- If `J` is empty the link is constant, hence `0` or `±1` everywhere (Boolean `f`). -/
lemma link_constant_of_J_empty {q n : ℕ} (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (i : Fin n) (a b : ZMod q) (h : Jset f i a b = ∅) :
    ∃ c : ℂ, (∀ x, link f i a b x = c) ∧ (c = 0 ∨ c = 1 ∨ c = -1) := by
  classical
  obtain ⟨c, h', hrep⟩ := link_additive f hd i a b
  have hconst : ∀ m t, h' m t = h' m 0 := by
    intro m t
    have hm : m ∉ Jset f i a b := by rw [h]; exact Finset.notMem_empty m
    have hnd : ¬ Dep f i a b m := by
      intro hdep
      apply hm
      simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hdep
    rw [dep_iff_nonconst f i a b c h' hrep m] at hnd
    push Not at hnd
    exact hnd t 0
  have hall : ∀ x, link f i a b x = c + ∑ m, h' m 0 := by
    intro x
    rw [hrep]
    congr 1
    exact Finset.sum_congr rfl (fun m _ => hconst m (x m))
  refine ⟨c + ∑ m, h' m 0, hall, ?_⟩
  have h0 := link_mem_three f hb i a b 0
  rw [hall 0] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0
  rcases h0 with h0 | h0 | h0
  · exact Or.inr (Or.inr h0)
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)

end R2Q
