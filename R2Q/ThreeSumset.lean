import Mathlib

/-!
# Three one-coordinate functions with a three-point sumset

If `u`, `v`, `w` each take at least two values and every sum `u x + v y + w z` (over `ℂ`)
lies in a set `S` of at most three complex numbers, there is a contradiction.
This is the sumset hurdle of the r2q link lemma: sumsets of complex numbers are not ordered,
so the paper's Cauchy–Davenport argument is replaced by the four-case count below.
-/

namespace R2Q

theorem no_three_sumset_three {X Y Z : Type*} (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ)
    (S : Finset ℂ) (hS : S.card ≤ 3)
    (h : ∀ (x : X) (y : Y) (z : Z), u x + v y + w z ∈ S)
    (hu : ∃ x₁ x₂ : X, u x₁ ≠ u x₂) (hv : ∃ y₁ y₂ : Y, v y₁ ≠ v y₂)
    (hw : ∃ z₁ z₂ : Z, w z₁ ≠ w z₂) : False := by
  classical
  -- Step 1
  obtain ⟨x₁, x₂, hx⟩ := hu
  obtain ⟨y₁, y₂, hy⟩ := hv
  obtain ⟨z₁, z₂, hz⟩ := hw
  obtain ⟨α, ha⟩ : ∃ a : ℂ, a = u x₂ - u x₁ := ⟨_, rfl⟩
  obtain ⟨β, hb⟩ : ∃ b : ℂ, b = v y₂ - v y₁ := ⟨_, rfl⟩
  obtain ⟨γ, hc⟩ : ∃ c : ℂ, c = w z₂ - w z₁ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = u x₁ + v y₁ + w z₁ := ⟨_, rfl⟩
  have hα : α ≠ 0 := by rw [ha]; exact sub_ne_zero.mpr (Ne.symm hx)
  have hβ : β ≠ 0 := by rw [hb]; exact sub_ne_zero.mpr (Ne.symm hy)
  have hγ : γ ≠ 0 := by rw [hc]; exact sub_ne_zero.mpr (Ne.symm hz)
  -- Step 2
  obtain ⟨V, hV⟩ : ∃ V : Finset ℂ, V = S.image (fun s => s - t) := ⟨_, rfl⟩
  have hV3 : V.card ≤ 3 := by rw [hV]; exact Finset.card_image_le.trans hS
  have mem : ∀ (x : X) (y : Y) (z : Z) (e : ℂ), u x + v y + w z - t = e → e ∈ V := by
    intro x y z e he
    rw [hV]
    exact Finset.mem_image.mpr ⟨_, h x y z, he⟩
  have h0 : (0 : ℂ) ∈ V := mem x₁ y₁ z₁ _ (by rw [ht]; ring)
  have hαV : α ∈ V := mem x₂ y₁ z₁ _ (by rw [ht, ha]; ring)
  have hβV : β ∈ V := mem x₁ y₂ z₁ _ (by rw [ht, hb]; ring)
  have hγV : γ ∈ V := mem x₁ y₁ z₂ _ (by rw [ht, hc]; ring)
  have hαβ : α + β ∈ V := mem x₂ y₂ z₁ _ (by rw [ht, ha, hb]; ring)
  have hαγ : α + γ ∈ V := mem x₂ y₁ z₂ _ (by rw [ht, ha, hc]; ring)
  have hβγ : β + γ ∈ V := mem x₁ y₂ z₂ _ (by rw [ht, hb, hc]; ring)
  have hαβγ : α + β + γ ∈ V := mem x₂ y₂ z₂ _ (by rw [ht, ha, hb, hc]; ring)
  -- Step 3
  obtain ⟨s, hsub⟩ : ∃ s : ℂ, V ⊆ {0, α, s} := by
    have hα0 : α ∈ V.erase 0 := Finset.mem_erase.mpr ⟨hα, hαV⟩
    have hW : ((V.erase 0).erase α).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hα0, Finset.card_erase_of_mem h0]
      omega
    obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp hW
    refine ⟨s, fun x hxV => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : x = 0
    · exact Or.inl h1
    by_cases h2 : x = α
    · exact Or.inr (Or.inl h2)
    have : x ∈ (V.erase 0).erase α :=
      Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hxV⟩⟩
    exact Or.inr (Or.inr (Finset.mem_singleton.mp (hs this)))
  have mem3 : ∀ x ∈ V, x = 0 ∨ x = α ∨ x = s := by
    intro x hxV
    have := hsub hxV
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  -- Step 4
  have hβ' : β = α ∨ β = s := by
    rcases mem3 _ hβV with e | e | e
    · exact absurd e hβ
    · exact Or.inl e
    · exact Or.inr e
  have hγ' : γ = α ∨ γ = s := by
    rcases mem3 _ hγV with e | e | e
    · exact absurd e hγ
    · exact Or.inl e
    · exact Or.inr e
  rcases hβ' with e1 | e1 <;> rcases hγ' with e2 | e2
  · -- β = α, γ = α
    have hs2 : s = 2 * α := by
      rcases mem3 _ hαβ with e | e | e
      · exact absurd (by linear_combination e / 2 - e1 / 2) hα
      · exact absurd (by linear_combination e - e1) hα
      · linear_combination -e + e1
    rcases mem3 _ hαβγ with e | e | e
    · exact hα (by linear_combination e / 3 - e1 / 3 - e2 / 3)
    · exact hα (by linear_combination e / 2 - e1 / 2 - e2 / 2)
    · exact hα (by linear_combination e - e1 - e2 + hs2)
  · -- β = α, γ = s
    have hs2 : s = 2 * α := by
      rcases mem3 _ hαβ with e | e | e
      · exact absurd (by linear_combination e / 2 - e1 / 2) hα
      · exact absurd (by linear_combination e - e1) hα
      · linear_combination -e + e1
    rcases mem3 _ hαγ with e | e | e
    · exact hα (by linear_combination e / 3 - e2 / 3 - hs2 / 3)
    · exact hα (by linear_combination e / 2 - e2 / 2 - hs2 / 2)
    · exact hα (by linear_combination e - e2)
  · -- β = s, γ = α
    have hs2 : s = 2 * α := by
      rcases mem3 _ hαγ with e | e | e
      · exact absurd (by linear_combination e / 2 - e2 / 2) hα
      · exact absurd (by linear_combination e - e2) hα
      · linear_combination -e + e2
    rcases mem3 _ hαβ with e | e | e
    · exact hα (by linear_combination e / 3 - e1 / 3 - hs2 / 3)
    · exact hα (by linear_combination e / 2 - e1 / 2 - hs2 / 2)
    · exact hα (by linear_combination e - e1)
  · -- β = s, γ = s
    have hs0 : s ≠ 0 := e1 ▸ hβ
    have hs2 : α = 2 * s := by
      rcases mem3 _ hβγ with e | e | e
      · exact absurd (by linear_combination e / 2 - e1 / 2 - e2 / 2) hs0
      · linear_combination -e + e1 + e2
      · exact absurd (by linear_combination e - e1 - e2) hs0
    rcases mem3 _ hαβ with e | e | e
    · exact hs0 (by linear_combination e / 3 - e1 / 3 - hs2 / 3)
    · exact hs0 (by linear_combination e - e1)
    · exact hs0 (by linear_combination e / 2 - e1 / 2 - hs2 / 2)

end R2Q
