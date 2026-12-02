import R2Q.Defs
import R2Q.DegOneStructure
import R2Q.LinkAdditive
import R2Q.LinkBound
import R2Q.LinkGraph

/-!
# Stage B3b1: two-coordinate normal form (the case `J = {j,k}`)
-/

namespace R2Q
open Finset
open scoped Pointwise

/-- Four sums of two two-point real sets: three distinct values force equal gaps. -/
lemma gap_eq_of_three {x y r s : ℝ} (hxy : x < y) (hrs : r < s)
    (h3 : (({x, y} : Finset ℝ) + ({r, s} : Finset ℝ)).card = 3) : y - x = s - r := by
  by_contra hne
  have hne' : x + s ≠ y + r := by
    intro h; apply hne; linarith
  have hsub : ({x + r, x + s, y + r, y + s} : Finset ℝ) ⊆
      ({x, y} : Finset ℝ) + ({r, s} : Finset ℝ) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [Finset.mem_add]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨x, by simp, r, by simp, rfl⟩
    · exact ⟨x, by simp, s, by simp, rfl⟩
    · exact ⟨y, by simp, r, by simp, rfl⟩
    · exact ⟨y, by simp, s, by simp, rfl⟩
  have h4 : ({x + r, x + s, y + r, y + s} : Finset ℝ).card = 4 := by
    have a1 : x + r ∉ ({x + s, y + r, y + s} : Finset ℝ) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith
    have a2 : x + s ∉ ({y + r, y + s} : Finset ℝ) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨hne', ?_⟩
      intro h; linarith
    have a3 : y + r ≠ y + s := by intro h; linarith
    rw [card_insert_of_notMem a1, card_insert_of_notMem a2, card_pair a3]
  have := card_le_card hsub
  omega

/-- Three terms of an arithmetic progression with positive step inside `{-1,0,1}`. -/
lemma ap_three {v g : ℝ} (hg : 0 < g) (h1 : v ∈ ({-1, 0, 1} : Finset ℝ))
    (h2 : v + g ∈ ({-1, 0, 1} : Finset ℝ)) (h3 : v + 2 * g ∈ ({-1, 0, 1} : Finset ℝ)) :
    g = 1 ∧ v = -1 := by
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> constructor <;> linarith

lemma mem3_im {z : ℂ} (h : z ∈ ({-1, 0, 1} : Finset ℂ)) : z.im = 0 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp

lemma mem3_re {z : ℂ} (h : z ∈ ({-1, 0, 1} : Finset ℂ)) :
    z.re ∈ ({-1, 0, 1} : Finset ℝ) := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp

lemma card_eq_two_lt {A : Finset ℝ} (h : A.card = 2) : ∃ x y, x < y ∧ A = {x, y} := by
  obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, y, h, rfl⟩
  · exact ⟨y, x, h, Finset.pair_comm _ _⟩

/-- Two-coordinate normal form. If every sum `c + p s + r t` lies in `{-1, 0, 1}` and both `p`
and `r` are nonconstant, then `p` takes values `l, l+γ` and `r` takes values `ν, ν+γ` for a
common `γ = ±1`, and `c + l + ν = -γ`. (`λ` is a reserved keyword in Lean 4, hence `l`.) -/
theorem two_coord_values {q : ℕ} (hq : 2 ≤ q) (p r : ZMod q → ℂ) (c : ℂ)
    (hmem : ∀ s t, c + p s + r t ∈ ({-1, 0, 1} : Finset ℂ))
    (hp : ∃ s s', p s ≠ p s') (hr : ∃ t t', r t ≠ r t') :
    ∃ (l ν γ : ℂ), (γ = 1 ∨ γ = -1) ∧ c + l + ν = -γ ∧
      (∀ s, p s = l ∨ p s = l + γ) ∧ (∀ t, r t = ν ∨ r t = ν + γ) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set u0 : ℂ := c + p 0 + r 0 with hu0def
  have hu0im : u0.im = 0 := mem3_im (hmem 0 0)
  have hu0 : u0 = (u0.re : ℂ) := Complex.ext (by simp) (by simp [hu0im])
  -- realness
  set α : ZMod q → ℝ := fun s => (p s - p 0).re with hαdef
  set β : ZMod q → ℝ := fun t => (r t - r 0).re with hβdef
  have p_real : ∀ s, p s - p 0 = (α s : ℂ) := by
    intro s
    have him : (c + p s + r 0).im = 0 := mem3_im (hmem s 0)
    refine Complex.ext (by simp [hαdef]) ?_
    have : (p s - p 0).im = (c + p s + r 0).im - u0.im := by
      simp [hu0def]
    simp [this, him, hu0im]
  have r_real : ∀ t, r t - r 0 = (β t : ℂ) := by
    intro t
    have him : (c + p 0 + r t).im = 0 := mem3_im (hmem 0 t)
    refine Complex.ext (by simp [hβdef]) ?_
    have : (r t - r 0).im = (c + p 0 + r t).im - u0.im := by
      simp [hu0def]
    simp [this, him, hu0im]
  have pe : ∀ s, p s = p 0 + (α s : ℂ) := fun s => by rw [← p_real s]; ring
  have re' : ∀ t, r t = r 0 + (β t : ℂ) := fun t => by rw [← r_real t]; ring
  set A : Finset ℝ := univ.image α with hA
  set B : Finset ℝ := univ.image β with hB
  -- key membership
  have key : ∀ a ∈ A, ∀ b ∈ B, u0.re + a + b ∈ ({-1, 0, 1} : Finset ℝ) := by
    intro a ha b hb
    obtain ⟨s, -, rfl⟩ := mem_image.mp ha
    obtain ⟨t, -, rfl⟩ := mem_image.mp hb
    have hw : c + p s + r t = u0 + (α s : ℂ) + (β t : ℂ) := by
      rw [pe s, re' t, hu0def]; ring
    have := mem3_re (hmem s t)
    rw [hw] at this
    simpa using this
  have hAc : 2 ≤ A.card := by
    obtain ⟨s, s', hss⟩ := hp
    have : 1 < A.card := by
      rw [Finset.one_lt_card]
      refine ⟨α s, mem_image_of_mem _ (mem_univ _), α s', mem_image_of_mem _ (mem_univ _), ?_⟩
      intro h; apply hss; rw [pe s, pe s', h]
    omega
  have hBc : 2 ≤ B.card := by
    obtain ⟨t, t', htt⟩ := hr
    have : 1 < B.card := by
      rw [Finset.one_lt_card]
      refine ⟨β t, mem_image_of_mem _ (mem_univ _), β t', mem_image_of_mem _ (mem_univ _), ?_⟩
      intro h; apply htt; rw [re' t, re' t', h]
    omega
  set Tre : Finset ℝ := ({-1, 0, 1} : Finset ℝ).image (fun v => v - u0.re) with hTre
  have hTc : Tre.card ≤ 3 := (card_image_le).trans (card_le_three)
  have hsub : A + B ⊆ Tre := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    exact mem_image.mpr ⟨u0.re + a + b, key a ha b hb, by ring⟩
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hCD := card_add_le A B hAne hBne
  have hABc := card_le_card hsub
  have hA2 : A.card = 2 := by omega
  have hB2 : B.card = 2 := by omega
  have hAB3 : (A + B).card = 3 := by omega
  obtain ⟨x, y, hxy, hAxy⟩ := card_eq_two_lt hA2
  obtain ⟨r', s', hrs, hBrs⟩ := card_eq_two_lt hB2
  have hgap : y - x = s' - r' := by
    rw [hAxy, hBrs] at hAB3
    exact gap_eq_of_three hxy hrs hAB3
  set g := y - x with hg
  have hgpos : 0 < g := by rw [hg]; linarith
  have hxA : x ∈ A := by rw [hAxy]; simp
  have hyA : y ∈ A := by rw [hAxy]; simp
  have hrB : r' ∈ B := by rw [hBrs]; simp
  have hsB : s' ∈ B := by rw [hBrs]; simp
  have k1 := key x hxA r' hrB
  have k2 : u0.re + x + r' + g ∈ ({-1, 0, 1} : Finset ℝ) := by
    have := key x hxA s' hsB
    have e : u0.re + x + r' + g = u0.re + x + s' := by linarith
    rwa [e]
  have k3 : u0.re + x + r' + 2 * g ∈ ({-1, 0, 1} : Finset ℝ) := by
    have := key y hyA s' hsB
    have e : u0.re + x + r' + 2 * g = u0.re + y + s' := by linarith
    rwa [e]
  obtain ⟨hg1, hv0⟩ := ap_three hgpos k1 k2 k3
  refine ⟨p 0 + (x : ℂ), r 0 + (r' : ℂ), 1, Or.inl rfl, ?_, ?_, ?_⟩
  · have e : c + (p 0 + (x : ℂ)) + (r 0 + (r' : ℂ)) = u0 + (x : ℂ) + (r' : ℂ) := by
      rw [hu0def]; ring
    rw [e, hu0]
    have : ((u0.re + x + r' : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by rw [hv0]
    push_cast at this
    rw [this]
  · intro s
    have hs : α s ∈ A := mem_image_of_mem _ (mem_univ _)
    rw [hAxy] at hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h
    · left; rw [pe s, h]
    · right
      have : y = x + 1 := by linarith
      rw [pe s, h, this]; push_cast; ring
  · intro t
    have ht : β t ∈ B := mem_image_of_mem _ (mem_univ _)
    rw [hBrs] at ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with h | h
    · left; rw [re' t, h]
    · right
      have : s' = r' + 1 := by linarith
      rw [re' t, h, this]; push_cast; ring

end R2Q
