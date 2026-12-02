import R2Q.Activity

/-!
# Stage D2: non-adjacent vertices have disjoint activity regions
-/

namespace R2Q

open Finset

/-- Three pairwise distinct elements do not fit in a set of size at most two. -/
private lemma no_three {S : Finset ℂ} (hS : S.card ≤ 2) {e₁ e₂ e₃ : ℂ}
    (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S) (h₃ : e₃ ∈ S)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) : False := by
  have hsub : ({e₁, e₂, e₃} : Finset ℂ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc : ({e₁, e₂, e₃} : Finset ℂ).card = 3 :=
    Finset.card_eq_three.mpr ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- Two nonconstant one-coordinate functions cannot sum into a set of at most two complex numbers. -/
lemma no_two_sumset_two {X Y : Type*} (p : X → ℂ) (r : Y → ℂ) (c : ℂ) (S : Finset ℂ)
    (hS : S.card ≤ 2) (h : ∀ x y, c + p x + r y ∈ S)
    (hp : ∃ x₁ x₂ : X, p x₁ ≠ p x₂) (hr : ∃ y₁ y₂ : Y, r y₁ ≠ r y₂) : False := by
  obtain ⟨x₁, x₂, hA⟩ := hp
  obtain ⟨y₁, y₂, hB⟩ := hr
  have hA' : p x₁ - p x₂ ≠ 0 := sub_ne_zero.mpr hA
  have hB' : r y₁ - r y₂ ≠ 0 := sub_ne_zero.mpr hB
  have e1 := h x₁ y₁
  have e2 := h x₁ y₂
  have e3 := h x₂ y₁
  have e4 := h x₂ y₂
  have n12 : c + p x₁ + r y₁ ≠ c + p x₁ + r y₂ := fun he => hB' (by linear_combination he)
  have n13 : c + p x₁ + r y₁ ≠ c + p x₂ + r y₁ := fun he => hA' (by linear_combination he)
  have n24 : c + p x₁ + r y₂ ≠ c + p x₂ + r y₂ := fun he => hA' (by linear_combination he)
  have n34 : c + p x₂ + r y₁ ≠ c + p x₂ + r y₂ := fun he => hB' (by linear_combination he)
  have q23 : c + p x₁ + r y₂ = c + p x₂ + r y₁ := by
    by_contra hne
    exact no_three hS e1 e2 e3 n12 n13 hne
  have q14 : c + p x₁ + r y₁ = c + p x₂ + r y₂ := by
    by_contra hne
    exact no_three hS e1 e2 e4 n12 hne n24
  apply hB'
  have h2 : (2 : ℂ) * (r y₁ - r y₂) = 0 := by linear_combination q14 - q23
  rcases mul_eq_zero.mp h2 with h2 | h2
  · norm_num at h2
  · exact h2

/-- `Adj` is symmetric. -/
lemma adj_comm {q n : ℕ} (f : Pt q n → ℂ) (i j : Fin n) : Adj f i j ↔ Adj f j i := by
  constructor
  · rintro ⟨a, b, c, d, x, hx⟩
    exact ⟨c, d, a, b, x, by rwa [d2_comm] at hx⟩
  · rintro ⟨a, b, c, d, x, hx⟩
    exact ⟨c, d, a, b, x, by rwa [d2_comm] at hx⟩

/-- Without the edge `uv`, the `(u,v)`-slice splits into a constant plus two one-variable terms. -/
lemma slice_additive {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (u v : Fin n) (huv : u ≠ v)
    (hnadj : ¬ Adj f u v) (x : Pt q n) :
    ∃ (c : ℂ) (α β : ZMod q → ℂ),
      ∀ s t : ZMod q, f (setC (setC x u s) v t) = c + α s + β t := by
  have hz : ∀ a b c d : ZMod q, d2 f u v a b c d x = 0 := by
    intro a b c d
    by_contra hne
    exact hnadj ⟨a, b, c, d, x, hne⟩
  let g : Pt q 2 → ℂ := fun p => f (setC (setC x u (p 0)) v (p 1))
  have h01 : ∀ (a b c d : ZMod q) (p : Pt q 2), d2 g 0 1 a b c d p = d2 f u v a b c d x := by
    intro a b c d p
    simp [d2, g, setC]
  have hmix : ∀ (i j : Fin 2), i ≠ j → ∀ (a b c d : ZMod q) (p : Pt q 2),
      d2 g i j a b c d p = 0 := by
    intro i j hij a b c d p
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [h01]; exact hz a b c d
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [d2_comm, h01]; exact hz c d a b
    · exact absurd rfl hij
  obtain ⟨c, h', hrep⟩ := additive_of_no_mixed g hmix
  refine ⟨c, h' 0, h' 1, fun s t => ?_⟩
  have := hrep (fun k => if k = 0 then s else t)
  rw [Fin.sum_univ_two] at this
  simpa [g, add_assoc] using this

/-- **Stage D2 result.** Non-adjacent vertices have disjoint activity regions. -/
theorem disjoint_act {q n : ℕ} (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ Adj f u v) :
    ∀ x : Pt q n, ¬ (Act f u x ∧ Act f v x) := by
  rintro x ⟨⟨a, b, hab⟩, ⟨a', b', hab'⟩⟩
  obtain ⟨c, α, β, hrep⟩ := slice_additive f hd u v huv hnadj x
  have hU : ∀ s, setC (setC x u s) v (x v) = setC x u s := by
    intro s
    funext j
    simp only [setC, Function.update_apply]
    split_ifs with h1 h2 <;> subst_vars <;> simp_all
  have hV : ∀ t, setC (setC x u (x u)) v t = setC x v t := by
    intro t
    simp [setC]
  refine no_two_sumset_two α β c {0, 1} ((Finset.card_insert_le _ _).trans (by simp))
    (fun s t => ?_) ⟨a, b, ?_⟩ ⟨a', b', ?_⟩
  · rw [← hrep]
    rcases hb (setC (setC x u s) v t) with h | h <;> simp [h]
  · intro he
    apply hab
    rw [← hU a, ← hU b, hrep, hrep, he]
  · intro he
    apply hab'
    rw [← hV a', ← hV b', hrep, hrep, he]

/-- Consequently such a pair has a common neighbour, provided both activity regions are
nonempty (an irrelevant coordinate has no neighbours, so this hypothesis cannot be dropped). -/
theorem exists_common_neighbour {q n : ℕ} (f : Pt q n → ℂ) (hb : IsBool f)
    (hd : DegLE2 f) (u v : Fin n) (huv : u ≠ v) (hnadj : ¬ Adj f u v)
    (hu : ∃ y, Act f u y) (hv : ∃ z, Act f v z) :
    ∃ w : Fin n, Adj f u w ∧ Adj f v w := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨y, hy⟩ := hu
  obtain ⟨z, hz⟩ := hv
  let x : Pt q n := fun j => if Adj f u j then y j else if Adj f v j then z j else 0
  have hxu : Act f u x := by
    refine (act_congr f hd u x y (fun j hj => ?_)).mpr hy
    simp [x, hj]
  have hxv : Act f v x := by
    refine (act_congr f hd v x z (fun j hj => ?_)).mpr hz
    have hnu : ¬ Adj f u j := fun h => hno j h hj
    simp [x, hj, hnu]
  exact disjoint_act f hb hd u v huv hnadj x ⟨hxu, hxv⟩

end R2Q
