import R2Q.LinkSupport
import R2Q.Restrict

/-!
# Stage G1: the `(u,v)`-grid, the two line families, disjointness
-/

namespace R2Q

open Finset

variable {q n : ℕ} [NeZero q]

/-- The point with `x u = st.1`, `x v = st.2`, all other coordinates `0`. -/
def cell (u v : Fin n) (st : ZMod q × ZMod q) : Pt q n :=
  fun k => if k = u then st.1 else if k = v then st.2 else 0

open Classical in
/-- The activity grid of `i` in the `(u,v)` plane. -/
noncomputable def grid (g : Pt q n → ℂ) (i u v : Fin n) : Finset (ZMod q × ZMod q) :=
  Finset.univ.filter (fun st => Act g i (cell u v st))

lemma mem_grid {g : Pt q n → ℂ} {i u v : Fin n} {st : ZMod q × ZMod q} :
    st ∈ grid g i u v ↔ Act g i (cell u v st) := by
  simp [grid]

/-- A nonzero link puts its cell into the grid. -/
lemma cell_mem_grid_of_link {g : Pt q n → ℂ} {i u v : Fin n} {a b : ZMod q}
    {st : ZMod q × ZMod q} (h : link g i a b (cell u v st) ≠ 0) : st ∈ grid g i u v := by
  refine mem_grid.mpr ?_
  exact (act_iff_link g i (cell u v st)).mpr ⟨a, b, h⟩

/-- The `t`-th `u`-line: `x u` varies, `x v = t`. -/
def uLine (t : ZMod q) : Finset (ZMod q × ZMod q) := Finset.univ.image (fun s => (s, t))

/-- The `s`-th `v`-line: `x v` varies, `x u = s`. -/
def vLine (s : ZMod q) : Finset (ZMod q × ZMod q) := Finset.univ.image (fun t => (s, t))

lemma mem_uLine (t s : ZMod q) : (s, t) ∈ uLine t :=
  Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
lemma mem_vLine (s t : ZMod q) : (s, t) ∈ vLine s :=
  Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩

/-- If `R'` meets every `u`-line, a set disjoint from `R'` contains no full `u`-line. -/
theorem not_uLine_subset_of_meets {R R' : Finset (ZMod q × ZMod q)}
    (hdisj : Disjoint R R') (hmeet : ∀ t : ZMod q, ∃ s : ZMod q, (s, t) ∈ R') :
    ∀ t : ZMod q, ¬ uLine t ⊆ R := by
  intro t h
  obtain ⟨s, hs⟩ := hmeet t
  exact Finset.disjoint_left.mp hdisj (h (mem_uLine t s)) hs

/-- The same in the `v` direction. -/
theorem not_vLine_subset_of_meets {R R' : Finset (ZMod q × ZMod q)}
    (hdisj : Disjoint R R') (hmeet : ∀ s : ZMod q, ∃ t : ZMod q, (s, t) ∈ R') :
    ∀ s : ZMod q, ¬ vLine s ⊆ R := by
  intro s h
  obtain ⟨t, ht⟩ := hmeet s
  exact Finset.disjoint_left.mp hdisj (h (mem_vLine s t)) ht

theorem not_vLine_subset_of_uLine_subset {R R' : Finset (ZMod q × ZMod q)}
    (hdisj : Disjoint R R') {t : ZMod q} (h : uLine t ⊆ R') :
    ∀ s : ZMod q, ¬ vLine s ⊆ R := by
  intro s hs
  exact Finset.disjoint_left.mp hdisj (hs (mem_vLine s t)) (h (mem_uLine t s))

theorem not_uLine_subset_of_vLine_subset {R R' : Finset (ZMod q × ZMod q)}
    (hdisj : Disjoint R R') {s : ZMod q} (h : vLine s ⊆ R') :
    ∀ t : ZMod q, ¬ uLine t ⊆ R := by
  intro t ht
  exact Finset.disjoint_left.mp hdisj (ht (mem_uLine t s)) (h (mem_vLine s t))

/-- **The two activity grids are disjoint.** `a₁` and `a₂` are not adjacent,
`u ≠ v` are the two free coordinates, and `z` fixes everything else. -/
theorem grid_disjoint (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f) (z : Pt q n)
    (u v a₁ a₂ : Fin n) (huv : u ≠ v) (h1u : a₁ ≠ u) (h1v : a₁ ≠ v)
    (h2u : a₂ ≠ u) (h2v : a₂ ≠ v) (hnadj : ¬ Adj f a₁ a₂) :
    Disjoint (grid (restr f {u, v} z) a₁ u v) (grid (restr f {u, v} z) a₂ u v) := by
  -- `restr f {u,v} z` ignores the coordinate `a₁ ∉ {u,v}`, so the `a₁`-grid is empty.
  rw [Finset.disjoint_left]
  intro st hst1 _
  rw [mem_grid] at hst1
  obtain ⟨a, b, hab⟩ := hst1
  have hm : a₁ ∉ ({u, v} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1u, h1v⟩
  apply hab
  rw [restr_eq, restr_eq, rp_setC_not hm, rp_setC_not hm]

/-- If a link vanishes exactly on a cylinder `st.1 ∉ S`, then every cell with `st.1 ∈ S` is in the
grid, so the grid contains the whole `v`-line at that `s`. -/
theorem vLine_subset_grid {g : Pt q n → ℂ} {i u v : Fin n} {a b : ZMod q} {S : Finset (ZMod q)}
    (hcyl : ∀ st : ZMod q × ZMod q, link g i a b (cell u v st) ≠ 0 ↔ st.1 ∈ S)
    {s : ZMod q} (hs : s ∈ S) : vLine s ⊆ grid g i u v := by
  intro p hp
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
  exact cell_mem_grid_of_link ((hcyl (s, t)).mpr hs)

/-- The same for a support that does not depend on `x v` at all in the section:
`u`-lines get filled. -/
theorem uLine_subset_grid {g : Pt q n → ℂ} {i u v : Fin n} {a b : ZMod q} {S : Finset (ZMod q)}
    (hcyl : ∀ st : ZMod q × ZMod q, link g i a b (cell u v st) ≠ 0 ↔ st.2 ∈ S)
    {t : ZMod q} (ht : t ∈ S) : uLine t ⊆ grid g i u v := by
  intro p hp
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hp
  exact cell_mem_grid_of_link ((hcyl (s, t)).mpr ht)

end R2Q
