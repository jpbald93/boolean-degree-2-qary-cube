import R2Q.Defs
import R2Q.DegOneStructure

/-!
# Stage B1: the link is a constant plus a sum of one-coordinate functions
-/

namespace R2Q

variable {q n : ℕ}

/-- The link of `f` at coordinate `i`, between the values `a` and `b`. -/
def link (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) : Pt q n → ℂ :=
  fun x => d1 f i a b x

/-- `setC` on two distinct coordinates commutes (helper; `Function.update_comm`). -/
lemma setC_setC {q n : ℕ} {i j : Fin n} (h : i ≠ j) (x : Pt q n) (a b : ZMod q) :
    setC (setC x i a) j b = setC (setC x j b) i a := by
  simp [setC, Function.update_comm h]

/-- Setting the same coordinate twice keeps only the last value. -/
lemma setC_idem {q n : ℕ} (i : Fin n) (x : Pt q n) (a b : ZMod q) :
    setC (setC x i a) i b = setC x i b := by
  simp [setC, Function.update_idem]

/-- A link does not depend on its own coordinate. -/
lemma link_indep_i {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q)
    (x : Pt q n) (s : ZMod q) : link f i a b (setC x i s) = link f i a b x := by
  simp only [link, d1, setC_idem]

/-- Every second mixed difference of a link vanishes (this is what lets Stage A be applied). -/
lemma link_second_mixed_zero {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f)
    (i : Fin n) (a b : ZMod q) :
    ∀ (j k : Fin n), j ≠ k → ∀ (a' b' c' d' : ZMod q) (x : Pt q n),
      d2 (link f i a b) j k a' b' c' d' x = 0 := by
  intro j k hjk a' b' c' d' x
  by_cases hji : j = i
  · subst hji
    simp only [d2, setC_setC hjk, link_indep_i]
    ring
  · by_cases hki : k = i
    · subst hki
      simp only [d2, link_indep_i]
      ring
    · have hij : i ≠ j := fun h => hji h.symm
      have hik : i ≠ k := fun h => hki h.symm
      have h3 := hd j k i hjk hji hki a' b' c' d' a b x
      have e : ∀ (s t u : ZMod q),
          setC (setC (setC x j s) k t) i u = setC (setC (setC x i u) j s) k t := by
        intro s t u
        rw [← setC_setC hik, ← setC_setC hij]
      simp only [d3, d2] at h3
      simp only [d2, link, d1, e]
      rw [← h3]
      ring

/-- **Stage B1 result.** A link of a degree-≤-2 function is a constant plus a sum of
functions of one coordinate each. -/
theorem link_additive {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f)
    (i : Fin n) (a b : ZMod q) :
    ∃ (c : ℂ) (h' : Fin n → ZMod q → ℂ), ∀ x, link f i a b x = c + ∑ j, h' j (x j) :=
  additive_of_no_mixed (link f i a b) (link_second_mixed_zero f hd i a b)

end R2Q
