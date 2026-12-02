import R2Q.Defs
import R2Q.DegOneStructure
import R2Q.LinkAdditive
import R2Q.ThreeSumset

/-!
# Stage B2b: the link depends on at most two coordinates
-/

namespace R2Q

variable {q n : ℕ}

/-- `j` is a coordinate the link actually depends on. -/
def Dep (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (j : Fin n) : Prop :=
  ∃ (s : ZMod q) (y : Pt q n), link f i a b (setC y j s) ≠ link f i a b y

/-- The set of coordinates the link depends on (paper: `J`). -/
noncomputable def Jset (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => Dep f i a b j)

/-- A link of a Boolean function takes only the values `-1`, `0`, `1`. -/
lemma link_mem_three (f : Pt q n → ℂ) (hb : IsBool f) (i : Fin n) (a b : ZMod q)
    (x : Pt q n) : link f i a b x ∈ ({-1, 0, 1} : Finset ℂ) := by
  simp only [link, d1]
  rcases hb (setC x i a) with h1 | h1 <;> rcases hb (setC x i b) with h2 | h2 <;>
    simp [h1, h2]

/-- Dependence on `j` is the same as non-constancy of the `j`-th summand. -/
lemma dep_iff_nonconst (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (c : ℂ)
    (h' : Fin n → ZMod q → ℂ) (hrep : ∀ x, link f i a b x = c + ∑ j, h' j (x j))
    (j : Fin n) : Dep f i a b j ↔ ∃ s t : ZMod q, h' j s ≠ h' j t := by
  classical
  constructor
  · rintro ⟨s, y, hne⟩
    by_contra hall
    push Not at hall
    apply hne
    rw [hrep, hrep]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : m = j
    · subst hm
      exact hall _ _
    · simp [setC, hm]
  · rintro ⟨s, t, hst⟩
    refine ⟨s, setC (0 : Pt q n) j t, ?_⟩
    intro heq
    rw [setC_idem, hrep, hrep] at heq
    have hsum := add_left_cancel heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
    have hrest : ∑ m ∈ Finset.univ.erase j, h' m (setC (0 : Pt q n) j s m)
        = ∑ m ∈ Finset.univ.erase j, h' m (setC (0 : Pt q n) j t m) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hmj : m ≠ j := Finset.ne_of_mem_erase hm
      simp [setC, hmj]
    rw [hrest] at hsum
    have := add_right_cancel hsum
    simp [setC] at this
    exact hst this

/-- **Stage B2b result.** A Boolean degree-≤-2 function's link depends on at most two
coordinates other than its own. -/
theorem card_J_le_two {q n : ℕ} (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (i : Fin n) (a b : ZMod q) : (Jset f i a b).card ≤ 2 := by
  classical
  obtain ⟨c, h', hrep⟩ := link_additive f hd i a b
  by_contra hle
  rw [not_le] at hle
  obtain ⟨t, ht, hcard⟩ :=
    Finset.exists_subset_card_eq (show 3 ≤ (Jset f i a b).card by omega)
  obtain ⟨j, k, l, hjk, hjl, hkl, rfl⟩ := Finset.card_eq_three.mp hcard
  have memJ : ∀ m, m ∈ ({j, k, l} : Finset (Fin n)) → Dep f i a b m := by
    intro m hm
    have := ht hm
    simp only [Jset, Finset.mem_filter] at this
    convert this.2
  have huj := (dep_iff_nonconst f i a b c h' hrep j).mp (memJ j (by simp))
  have huk := (dep_iff_nonconst f i a b c h' hrep k).mp (memJ k (by simp))
  have hul := (dep_iff_nonconst f i a b c h' hrep l).mp (memJ l (by simp))
  set T : Finset (Fin n) := {j, k, l} with hT
  set Δ : ℂ := c + ∑ m ∈ Tᶜ, h' m ((0 : Pt q n) m) with hΔ
  refine no_three_sumset_three (h' j) (h' k) (h' l)
    (({-1, 0, 1} : Finset ℂ).image (fun s => s - Δ)) (Finset.card_image_le.trans ?_)
    ?_ huj huk hul
  · exact Finset.card_le_three
  · intro x y z
    set p : Pt q n := setC (setC (setC (0 : Pt q n) j x) k y) l z with hp
    refine Finset.mem_image.mpr ⟨link f i a b p, link_mem_three f hb i a b p, ?_⟩
    have hpj : p j = x := by
      simp [hp, setC, hjk, hjl]
    have hpk : p k = y := by
      simp [hp, setC, hkl]
    have hpl : p l = z := by
      simp [hp, setC]
    have hrest : ∑ m ∈ Tᶜ, h' m (p m) = ∑ m ∈ Tᶜ, h' m ((0 : Pt q n) m) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm' : m ∉ T := Finset.mem_compl.mp hm
      simp only [hT, Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
      obtain ⟨h1, h2, h3⟩ := hm'
      simp [hp, setC, h1, h2, h3]
    have hT3 : ∑ m ∈ T, h' m (p m) = h' j x + h' k y + h' l z := by
      have hjT : j ∉ ({k, l} : Finset (Fin n)) := by simp [hjk, hjl]
      have hkT : k ∉ ({l} : Finset (Fin n)) := by simp [hkl]
      rw [hT, Finset.sum_insert hjT, Finset.sum_insert hkT, Finset.sum_singleton,
        hpj, hpk, hpl]
      ring
    rw [hrep, ← Finset.sum_add_sum_compl T, hT3, hrest, hΔ]
    ring

end R2Q
