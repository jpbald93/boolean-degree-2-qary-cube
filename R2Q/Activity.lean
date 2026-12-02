import R2Q.Rows

/-!
# Stage D1: activity regions depend only on the neighbourhood
-/

namespace R2Q

open Finset

variable {q n : ℕ}

/-- The activity region of `i`: changing `x_i` alone can change `f`. -/
def Act (f : Pt q n → ℂ) (i : Fin n) (x : Pt q n) : Prop :=
  ∃ a b : ZMod q, f (setC x i a) ≠ f (setC x i b)

/-- `Act i` is exactly "some link of `i` is nonzero at `x`". -/
lemma act_iff_link (f : Pt q n → ℂ) (i : Fin n) (x : Pt q n) :
    Act f i x ↔ ∃ a b : ZMod q, link f i a b x ≠ 0 := by
  simp only [Act, link, d1, ne_eq, sub_eq_zero]

/-- A link depends only on the coordinates in `Jset`. -/
lemma link_congr {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (i : Fin n) (a b : ZMod q)
    (x y : Pt q n) (h : ∀ j ∈ Jset f i a b, x j = y j) :
    link f i a b x = link f i a b y := by
  classical
  obtain ⟨c, h', hrep⟩ := link_additive f hd i a b
  rw [hrep x, hrep y]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hm : m ∈ Jset f i a b
  · rw [h m hm]
  · have hc := const_of_notMem_J f i a b c h' hrep m hm
    rw [hc (x m), hc (y m)]

/-- Activity of `i` depends only on the coordinates in `N(i)`. -/
lemma act_congr {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (i : Fin n) (x y : Pt q n)
    (h : ∀ j, Adj f i j → x j = y j) : (Act f i x ↔ Act f i y) := by
  rw [act_iff_link, act_iff_link]
  have key : ∀ a b : ZMod q, link f i a b x = link f i a b y := fun a b =>
    link_congr f hd i a b x y (fun j hj => h j (Jset_subset_adj f i a b j hj))
  simp only [key]

/-- A relevant coordinate has a nonempty activity region. -/
lemma act_nonempty (f : Pt q n → ℂ) (i : Fin n) (h : Relevant f i) : ∃ x, Act f i x := by
  obtain ⟨a, b, x, hx⟩ := h
  exact ⟨x, a, b, hx⟩

end R2Q
