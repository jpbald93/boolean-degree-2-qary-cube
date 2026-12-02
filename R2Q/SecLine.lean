import R2Q.Grid
import R2Q.LinkGraph

/-!
# Stage G3a: from a nonzero link to a full line in the grid
-/

namespace R2Q

open Finset

variable {q n : ℕ}

/-- Activity of a restricted function is activity of the original at the restricted point. -/
lemma act_restr (f : Pt q n → ℂ) (W : Finset (Fin n)) (z : Pt q n) {i : Fin n} (hi : i ∈ W)
    (x : Pt q n) : Act (restr f W z) i x ↔ Act f i (rp W z x) := by
  simp only [Act, restr_eq, rp_setC_mem hi]

/-- If `a₂` is not adjacent to `a₁`, no link of `a₁` depends on `x a₂`. -/
lemma notMem_Jset_of_not_adj (f : Pt q n → ℂ) {a₁ a₂ : Fin n} (hnadj : ¬ Adj f a₁ a₂)
    (a b : ZMod q) : a₂ ∉ Jset f a₁ a b :=
  fun h => hnadj (Jset_subset_adj f a₁ a b a₂ h)

variable [NeZero q]

/-- Core: a nonzero link at `p`, independent of `u`, `a₂`, gives activity in the section at any
cell agreeing with `p` in `v`. -/
private lemma act_sec_of_link (f : Pt q n → ℂ) (hd : DegLE2 f) (p : Pt q n)
    (a₁ a₂ u v : Fin n) (a b : ZMod q) (st : ZMod q × ZMod q) (hst : cell u v st v = p v)
    (h : link f a₁ a b p ≠ 0) (hu : u ∉ Jset f a₁ a b) (ha₂ : a₂ ∉ Jset f a₁ a b) :
    st ∈ grid (restr f {a₁, a₂, u, v} p) a₁ u v := by
  rw [mem_grid, act_restr f _ p (by simp), act_iff_link]
  refine ⟨a, b, ?_⟩
  rwa [link_congr f hd a₁ a b _ p]
  intro j hj
  have hju : j ≠ u := fun e => hu (e ▸ hj)
  have hja₂ : j ≠ a₂ := fun e => ha₂ (e ▸ hj)
  have hja₁ : j ≠ a₁ := fun e => not_adj_self f a₁ (e ▸ Jset_subset_adj f a₁ a b j hj)
  by_cases hjv : j = v
  · subst hjv
    simp [rp, hst]
  · have : j ∉ ({a₁, a₂, u, v} : Finset (Fin n)) := by simp [hju, hja₂, hja₁, hjv]
    simp [rp, this]

/-- **Stage G3a result.** -/
theorem uLine_subset_grid_sec (f : Pt q n → ℂ) (hd : DegLE2 f) (p : Pt q n)
    (a₁ a₂ u v : Fin n) (a b : ZMod q) (huv : u ≠ v)
    (h : link f a₁ a b p ≠ 0) (hu : u ∉ Jset f a₁ a b) (ha₂ : a₂ ∉ Jset f a₁ a b) :
    uLine (p v) ⊆ grid (restr f {a₁, a₂, u, v} p) a₁ u v := by
  intro st hst
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hst
  exact act_sec_of_link f hd p a₁ a₂ u v a b _ (by simp [cell, Ne.symm huv]) h hu ha₂

/-- The same in the `v` direction (swap the roles of `u` and `v`). -/
theorem vLine_subset_grid_sec (f : Pt q n → ℂ) (hd : DegLE2 f) (p : Pt q n)
    (a₁ a₂ u v : Fin n) (a b : ZMod q) (huv : u ≠ v)
    (h : link f a₁ a b p ≠ 0) (hv : v ∉ Jset f a₁ a b) (ha₂ : a₂ ∉ Jset f a₁ a b) :
    vLine (p u) ⊆ grid (restr f {a₁, a₂, u, v} p) a₁ u v := by
  intro st hst
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hst
  rw [mem_grid, act_restr f _ p (by simp), act_iff_link]
  refine ⟨a, b, ?_⟩
  rwa [link_congr f hd a₁ a b _ p]
  intro j hj
  have hjv : j ≠ v := fun e => hv (e ▸ hj)
  have hja₂ : j ≠ a₂ := fun e => ha₂ (e ▸ hj)
  have hja₁ : j ≠ a₁ := fun e => not_adj_self f a₁ (e ▸ Jset_subset_adj f a₁ a b j hj)
  by_cases hju : j = u
  · subst hju
    simp [rp, cell]
  · have : j ∉ ({a₁, a₂, u, v} : Finset (Fin n)) := by simp [hju, hja₂, hja₁, hjv]
    simp [rp, this]

/-- **The two section grids are disjoint** for a non-adjacent pair. -/
theorem grid_disjoint_sec (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f) (p : Pt q n)
    (a₁ a₂ u v : Fin n) (hne : a₁ ≠ a₂) (huv : u ≠ v) (hnadj : ¬ Adj f a₁ a₂) :
    Disjoint (grid (restr f {a₁, a₂, u, v} p) a₁ u v)
      (grid (restr f {a₁, a₂, u, v} p) a₂ u v) := by
  rw [Finset.disjoint_left]
  intro st h1 h2
  rw [mem_grid] at h1 h2
  have hn : ¬ Adj (restr f {a₁, a₂, u, v} p) a₁ a₂ := by
    rw [restr_adj_iff f hd _ p (by simp) (by simp)]
    exact hnadj
  exact disjoint_act _ (restr_isBool f hb _ p) (restr_degle2 f hd _ p) a₁ a₂ hne hn
    (cell u v st) ⟨h1, h2⟩

end R2Q
