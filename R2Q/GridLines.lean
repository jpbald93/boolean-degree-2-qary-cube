import R2Q.Grid
import R2Q.LinkSupport

/-!
# Stage G2: the activity grid meets every line
-/

namespace R2Q

open Finset

variable {q n : ℕ}

/-- An adjacency gives a link that depends on that coordinate. -/
lemma exists_mem_Jset_of_adj {q n : ℕ} (g : Pt q n → ℂ) (k u : Fin n)
    (h : Adj g k u) : ∃ a b : ZMod q, u ∈ Jset g k a b := by
  classical
  obtain ⟨a, b, -, hdep⟩ := edge_gives_dep g k u h
  refine ⟨a, b, ?_⟩
  simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
  convert hdep

lemma cell_fst [NeZero q] (u v : Fin n) (st : ZMod q × ZMod q) : cell u v st u = st.1 := by
  simp [cell]

lemma cell_snd [NeZero q] {u v : Fin n} (huv : u ≠ v) (st : ZMod q × ZMod q) :
    cell u v st v = st.2 := by
  simp [cell, huv.symm]

/-- `J` contains `u`, sits inside `{u, v}`: it is `{u}` or `{u, v}`. -/
lemma Jset_cases (g : Pt q n → ℂ) (k u v : Fin n) (a b : ZMod q)
    (hN : ∀ m : Fin n, Adj g k m → m = u ∨ m = v) (hu : u ∈ Jset g k a b) :
    Jset g k a b = {u} ∨ Jset g k a b = {u, v} := by
  classical
  by_cases hv : v ∈ Jset g k a b
  · right
    ext m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hm => hN m (Jset_subset_adj g k a b m hm)
    · rintro (rfl | rfl) <;> assumption
  · left
    ext m
    simp only [Finset.mem_singleton]
    constructor
    · intro hm
      rcases hN m (Jset_subset_adj g k a b m hm) with h | h
      · exact h
      · exact absurd (h ▸ hm) hv
    · rintro rfl; exact hu

/-- A nonconstant Boolean function attains every value. -/
lemma bool_attains {α : Type*} (σ : α → Bool) (h : ∃ s s', σ s ≠ σ s') (b : Bool) :
    ∃ s, σ s = b := by
  obtain ⟨s, s', hs⟩ := h
  cases b <;> cases hσ : σ s <;> cases hσ' : σ s' <;> simp_all <;> first
    | exact ⟨s, hσ⟩ | exact ⟨s', hσ'⟩

private lemma meets_uLines [NeZero q] (hq : 2 ≤ q) (g : Pt q n → ℂ) (hb : IsBool g)
    (hd : DegLE2 g) (k u v : Fin n) (hku : k ≠ u) (hkv : k ≠ v) (huv : u ≠ v)
    (hN : ∀ m : Fin n, Adj g k m → m = u ∨ m = v) (hu : Adj g k u) :
    ∀ t : ZMod q, ∃ s : ZMod q, (s, t) ∈ grid g k u v := by
  intro t
  obtain ⟨a, b, hJu⟩ := exists_mem_Jset_of_adj g k u hu
  rcases Jset_cases g k u v a b hN hJu with hJ | hJ
  · obtain ⟨S, ⟨s, hs⟩, hS⟩ := support_single_coord hq g hb hd k u hku.symm a b hJ
    refine ⟨s, cell_mem_grid_of_link (a := a) (b := b) ?_⟩
    rw [hS, cell_fst]
    exact hs
  · obtain ⟨σ, τ, hσ, -, hst⟩ :=
      support_two_coord hq g hb hd k u v huv hku.symm hkv.symm a b hJ
    obtain ⟨s, hs⟩ := bool_attains σ hσ (τ t)
    refine ⟨s, cell_mem_grid_of_link (a := a) (b := b) ?_⟩
    rw [hst, cell_fst, cell_snd huv]
    exact hs

private lemma meets_vLines [NeZero q] (hq : 2 ≤ q) (g : Pt q n → ℂ) (hb : IsBool g)
    (hd : DegLE2 g) (k u v : Fin n) (hku : k ≠ u) (hkv : k ≠ v) (huv : u ≠ v)
    (hN : ∀ m : Fin n, Adj g k m → m = u ∨ m = v) (hv : Adj g k v) :
    ∀ s : ZMod q, ∃ t : ZMod q, (s, t) ∈ grid g k u v := by
  intro s
  obtain ⟨a, b, hJv⟩ := exists_mem_Jset_of_adj g k v hv
  have hN' : ∀ m : Fin n, Adj g k m → m = v ∨ m = u := fun m hm => (hN m hm).symm
  rcases Jset_cases g k v u a b hN' hJv with hJ | hJ
  · obtain ⟨S, ⟨t, ht⟩, hS⟩ := support_single_coord hq g hb hd k v hkv.symm a b hJ
    refine ⟨t, cell_mem_grid_of_link (a := a) (b := b) ?_⟩
    rw [hS, cell_snd huv]
    exact ht
  · obtain ⟨σ, τ, hσ, -, hst⟩ :=
      support_two_coord hq g hb hd k v u huv.symm hkv.symm hku.symm a b hJ
    obtain ⟨t, ht⟩ := bool_attains σ hσ (τ s)
    refine ⟨t, cell_mem_grid_of_link (a := a) (b := b) ?_⟩
    rw [hst, cell_fst, cell_snd huv]
    exact ht

/-- **Stage G2 result.** If every adjacency of `k` is inside `{u, v}` and `k ∼ u`, `k ∼ v`, then the
activity grid of `k` meets every `u`-line and every `v`-line. -/
theorem grid_meets_all {q n : ℕ} [NeZero q] (hq : 2 ≤ q) (g : Pt q n → ℂ) (hb : IsBool g)
    (hd : DegLE2 g)
    (k u v : Fin n) (hku : k ≠ u) (hkv : k ≠ v) (huv : u ≠ v)
    (hN : ∀ m : Fin n, Adj g k m → m = u ∨ m = v)
    (hu : Adj g k u) (hv : Adj g k v) :
    (∀ t : ZMod q, ∃ s : ZMod q, (s, t) ∈ grid g k u v) ∧
      (∀ s : ZMod q, ∃ t : ZMod q, (s, t) ∈ grid g k u v) :=
  ⟨meets_uLines hq g hb hd k u v hku hkv huv hN hu,
    meets_vLines hq g hb hd k u v hku hkv huv hN hv⟩

end R2Q
