import R2Q.Defs

/-!
# Stage A: structure of functions with no mixed differences, and a sumset bound

* `additive_of_no_mixed`: if every second mixed difference of `f` vanishes, then `f` is a
  constant plus a sum of functions of one coordinate each.
* `card_add_le`: `|A| + |B| - 1 ≤ |A + B|` for nonempty finite sets of reals.
-/

namespace R2Q

open Finset

variable {q n : ℕ}

/-- The first difference of `f` in coordinate `k`, between `t` and `0`, at `y`. -/
def dz (f : Pt q n → ℂ) (k : Fin n) (t : ZMod q) (y : Pt q n) : ℂ :=
  f (setC y k t) - f (setC y k 0)

/-- Changing one coordinate does not change `dz`, when mixed differences vanish. -/
lemma dz_setC (f : Pt q n → ℂ)
    (h : ∀ (i j : Fin n), i ≠ j → ∀ (a b c d : ZMod q) (x : Pt q n), d2 f i j a b c d x = 0)
    (k p : Fin n) (t s : ZMod q) (y : Pt q n) :
    dz f k t (setC y p s) = dz f k t y := by
  by_cases hpk : p = k
  · subst hpk
    simp [dz, setC, Function.update_idem]
  · have := h p k hpk s (y p) t 0 y
    have hy : setC y p (y p) = y := by simp [setC]
    rw [d2, hy] at this
    unfold dz
    linear_combination this

/-- `dz f k t` does not depend on the base point. -/
lemma dz_const (f : Pt q n → ℂ)
    (h : ∀ (i j : Fin n), i ≠ j → ∀ (a b c d : ZMod q) (x : Pt q n), d2 f i j a b c d x = 0)
    (k : Fin n) (t : ZMod q) (y z : Pt q n) : dz f k t y = dz f k t z := by
  classical
  suffices H : ∀ s : Finset (Fin n), ∀ y z : Pt q n, (∀ i ∉ s, y i = z i) →
      dz f k t y = dz f k t z from H univ y z (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y z hyz
    have : y = z := funext fun i => hyz i (by simp)
    rw [this]
  | insert p s _ ih =>
    intro y z hyz
    rw [← dz_setC f h k p t (z p) y]
    apply ih
    intro i hi
    by_cases hip : i = p
    · subst hip; simp [setC]
    · simp only [setC, Function.update_of_ne hip]
      exact hyz i (by simp [hip, hi])

/-- **Additive structure.** If all second mixed differences vanish, `f` is a constant plus
a sum of functions of single coordinates. -/
theorem additive_of_no_mixed {q n : ℕ} (f : Pt q n → ℂ)
    (h : ∀ (i j : Fin n), i ≠ j → ∀ (a b c d : ZMod q) (x : Pt q n), d2 f i j a b c d x = 0) :
    ∃ (c : ℂ) (h' : Fin n → ZMod q → ℂ), ∀ x, f x = c + ∑ i, h' i (x i) := by
  refine ⟨f 0, fun k t => dz f k t 0, fun x => ?_⟩
  -- partial points: coordinates `< m` taken from `x`, the rest `0`
  let P : ℕ → Pt q n := fun m i => if (i : ℕ) < m then x i else 0
  let g : ℕ → ℂ := fun m => f (P m)
  let H : ℕ → ℂ := fun m => if hm : m < n then dz f ⟨m, hm⟩ (x ⟨m, hm⟩) 0 else 0
  have hstep : ∀ m ∈ range n, g (m + 1) - g m = H m := by
    intro m hm
    have hm' : m < n := mem_range.1 hm
    set kk : Fin n := ⟨m, hm'⟩
    have h1 : P (m + 1) = setC (P m) kk (x kk) := by
      funext i
      by_cases hi : i = kk
      · subst hi; simp [P, setC, kk]
      · have hi' : (i : ℕ) ≠ m := fun e => hi (Fin.ext e)
        simp only [P, setC, Function.update_of_ne hi]
        by_cases hlt : (i : ℕ) < m
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ (i : ℕ) < m + 1 := by omega
          simp [hlt, this]
    have h0 : P m = setC (P m) kk 0 := by
      funext i
      by_cases hi : i = kk
      · subst hi; simp [P, setC, kk]
      · simp [setC, Function.update_of_ne hi]
    have : g (m + 1) - g m = dz f kk (x kk) (P m) := by
      simp only [g, dz]
      rw [← h1, ← h0]
    rw [this, dz_const f h kk (x kk) (P m) 0]
    simp [H, hm', kk]
  have htel := Finset.sum_range_sub g n
  rw [Finset.sum_congr rfl hstep] at htel
  have hPn : P n = x := by
    funext i; simp [P, i.isLt]
  have hP0 : P 0 = 0 := by
    funext i; simp [P]
  have hsum : ∑ i : Fin n, dz f i (x i) 0 = ∑ m ∈ range n, H m := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [H, i.isLt]
  rw [hsum, htel]
  simp only [g, hPn, hP0]
  ring

open scoped Pointwise

/-- **Sumset bound over `ℝ`.** -/
theorem card_add_le (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card :=
  cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB

end R2Q

#print axioms R2Q.additive_of_no_mixed
#print axioms R2Q.card_add_le
