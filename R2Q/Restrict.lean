import R2Q.Graph

/-!
# Stage E1: restriction and the base-point independence of `d2`
-/

namespace R2Q

open Finset

/-- Changing a third coordinate does not change a second mixed difference. -/
lemma d2_setC {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (i j : Fin n) (hij : i ≠ j)
    (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (a b c d s : ZMod q) (y : Pt q n) :
    d2 f i j a b c d (setC y k s) = d2 f i j a b c d y := by
  have h := hd i j k hij (Ne.symm hki) (Ne.symm hkj) a b c d s (y k) y
  have hy : setC y k (y k) = y := by simp [setC]
  rw [d3, hy] at h
  exact sub_eq_zero.mp h

/-- Changing any coordinate does not change a second mixed difference. -/
lemma d2_setC_any {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (i j : Fin n) (hij : i ≠ j)
    (k : Fin n) (a b c d s : ZMod q) (y : Pt q n) :
    d2 f i j a b c d (setC y k s) = d2 f i j a b c d y := by
  by_cases hki : k = i
  · subst hki
    simp only [d2, setC_idem]
  by_cases hkj : k = j
  · subst hkj
    simp only [d2, setC_setC (Ne.symm hij), setC_idem]
  exact d2_setC f hd i j hij k hki hkj a b c d s y

/-- `d2` does not depend on the base point at all. -/
lemma d2_const {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (i j : Fin n) (a b c d : ZMod q)
    (y y' : Pt q n) : d2 f i j a b c d y = d2 f i j a b c d y' := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [d2_self, d2_self]
  suffices H : ∀ s : Finset (Fin n), ∀ y y' : Pt q n, (∀ k ∉ s, y k = y' k) →
      d2 f i j a b c d y = d2 f i j a b c d y' from H univ y y' (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y y' hyy
    have : y = y' := funext fun k => hyy k (by simp)
    rw [this]
  | insert p s _ ih =>
    intro y y' hyy
    rw [← d2_setC_any f hd i j hij p a b c d (y' p) y]
    apply ih
    intro k hk
    by_cases hkp : k = p
    · subst hkp; simp [setC]
    · simp only [setC, Function.update_of_ne hkp]
      exact hyy k (by simp [hkp, hk])

/-- Hence `d2` is independent of the base point, as soon as two base points agree off `{i, j}`. -/
lemma d2_indep {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (i j : Fin n) (a b c d : ZMod q)
    (y y' : Pt q n) (h : ∀ k, k ≠ i → k ≠ j → y k = y' k) :
    d2 f i j a b c d y = d2 f i j a b c d y' :=
  d2_const f hd i j a b c d y y'

/-- Fix the coordinates outside `W` at `z`. -/
def restr {q n : ℕ} (f : Pt q n → ℂ) (W : Finset (Fin n)) (z : Pt q n) : Pt q n → ℂ :=
  fun x => f (fun k => if k ∈ W then x k else z k)

/-- The restricted point. -/
def rp {q n : ℕ} (W : Finset (Fin n)) (z x : Pt q n) : Pt q n :=
  fun k => if k ∈ W then x k else z k

lemma restr_eq {q n : ℕ} (f : Pt q n → ℂ) (W : Finset (Fin n)) (z x : Pt q n) :
    restr f W z x = f (rp W z x) := rfl

lemma rp_setC_mem {q n : ℕ} {W : Finset (Fin n)} {m : Fin n} (hm : m ∈ W) (z x : Pt q n)
    (v : ZMod q) : rp W z (setC x m v) = setC (rp W z x) m v := by
  funext k
  by_cases hk : k = m
  · subst hk; simp [rp, setC, hm]
  · simp [rp, setC, Function.update_of_ne hk]

lemma rp_setC_not {q n : ℕ} {W : Finset (Fin n)} {m : Fin n} (hm : m ∉ W) (z x : Pt q n)
    (v : ZMod q) : rp W z (setC x m v) = rp W z x := by
  funext k
  by_cases hk : k = m
  · subst hk; simp [rp, hm]
  · simp [rp, setC, Function.update_of_ne hk]

lemma restr_isBool {q n : ℕ} (f : Pt q n → ℂ) (hb : IsBool f) (W : Finset (Fin n)) (z : Pt q n) :
    IsBool (restr f W z) := fun _ => hb _

/-- A second mixed difference of the restricted function is the original one at the restricted point. -/
lemma restr_d2 {q n : ℕ} (f : Pt q n → ℂ) (W : Finset (Fin n)) (z : Pt q n)
    {i j : Fin n} (hi : i ∈ W) (hj : j ∈ W) (a b c d : ZMod q) (x : Pt q n) :
    d2 (restr f W z) i j a b c d x
      = d2 f i j a b c d (fun k => if k ∈ W then x k else z k) := by
  change _ = d2 f i j a b c d (rp W z x)
  simp only [d2, restr_eq, rp_setC_mem hj, rp_setC_mem hi]

/-- If `i ∉ W`, every `d2` of the restriction in `i` vanishes. -/
lemma restr_d2_not_left {q n : ℕ} (f : Pt q n → ℂ) (W : Finset (Fin n)) (z : Pt q n)
    {i j : Fin n} (hi : i ∉ W) (a b c d : ZMod q) (x : Pt q n) :
    d2 (restr f W z) i j a b c d x = 0 := by
  by_cases hij : i = j
  · subst hij; exact d2_self _ i a b c d x
  simp only [d2, setC_setC hij, restr_eq, rp_setC_not hi]
  ring

lemma restr_d2_not_right {q n : ℕ} (f : Pt q n → ℂ) (W : Finset (Fin n)) (z : Pt q n)
    {i j : Fin n} (hj : j ∉ W) (a b c d : ZMod q) (x : Pt q n) :
    d2 (restr f W z) i j a b c d x = 0 := by
  rw [d2_comm]
  exact restr_d2_not_left f W z hj c d a b x

lemma restr_degle2 {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (W : Finset (Fin n)) (z : Pt q n) :
    DegLE2 (restr f W z) := by
  intro i j k hij hik hjk a b c d e g x
  unfold d3
  by_cases hi : i ∈ W
  · by_cases hj : j ∈ W
    · rw [restr_d2 f W z hi hj, restr_d2 f W z hi hj]
      change d2 f i j a b c d (rp W z (setC x k e)) - d2 f i j a b c d (rp W z (setC x k g)) = 0
      by_cases hk : k ∈ W
      · rw [rp_setC_mem hk, rp_setC_mem hk]
        exact hd i j k hij hik hjk a b c d e g _
      · rw [rp_setC_not hk, rp_setC_not hk, sub_self]
    · rw [restr_d2_not_right f W z hj, restr_d2_not_right f W z hj, sub_self]
  · rw [restr_d2_not_left f W z hi, restr_d2_not_left f W z hi, sub_self]

/-- Adjacency inside `W` is unchanged by restriction. -/
lemma restr_adj_iff {q n : ℕ} (f : Pt q n → ℂ) (hd : DegLE2 f) (W : Finset (Fin n)) (z : Pt q n)
    {i j : Fin n} (hi : i ∈ W) (hj : j ∈ W) :
    Adj (restr f W z) i j ↔ Adj f i j := by
  constructor
  · rintro ⟨a, b, c, d, x, hx⟩
    exact ⟨a, b, c, d, _, by rwa [restr_d2 f W z hi hj] at hx⟩
  · rintro ⟨a, b, c, d, y, hy⟩
    refine ⟨a, b, c, d, y, ?_⟩
    rw [restr_d2 f W z hi hj, d2_const f hd i j a b c d _ y]
    exact hy

/-- A restricted adjacency only involves coordinates inside `W`. -/
lemma restr_adj_mem {q n : ℕ} (f : Pt q n → ℂ) (W : Finset (Fin n)) (z : Pt q n)
    {i j : Fin n} (h : Adj (restr f W z) i j) : i ∈ W ∧ j ∈ W := by
  obtain ⟨a, b, c, d, x, hx⟩ := h
  refine ⟨?_, ?_⟩
  · by_contra hi
    exact hx (restr_d2_not_left f W z hi a b c d x)
  · by_contra hj
    exact hx (restr_d2_not_right f W z hj a b c d x)

end R2Q
