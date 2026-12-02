import R2Q.Defs
import R2Q.DegOneStructure
import R2Q.LinkAdditive
import R2Q.LinkBound
import R2Q.LinkGraph
import R2Q.LinkTwoCoord

/-!
# Stage B3b2: support of a link with `|J| ≤ 2`
-/

namespace R2Q

open Finset

/-- Outside `J` the summands of the additive representation are constant. -/
lemma const_of_notMem_J {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (c : ℂ)
    (h' : Fin n → ZMod q → ℂ) (hrep : ∀ x, link f i a b x = c + ∑ j, h' j (x j))
    (m : Fin n) (hm : m ∉ Jset f i a b) : ∀ t, h' m t = h' m 0 := by
  classical
  have hnd : ¬ Dep f i a b m := by
    intro hdep
    apply hm
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
    convert hdep
  rw [dep_iff_nonconst f i a b c h' hrep m] at hnd
  push Not at hnd
  exact fun t => hnd t 0

/-- Inside `J` the summands are nonconstant. -/
lemma nonconst_of_mem_J {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (c : ℂ)
    (h' : Fin n → ZMod q → ℂ) (hrep : ∀ x, link f i a b x = c + ∑ j, h' j (x j))
    (m : Fin n) (hm : m ∈ Jset f i a b) : ∃ s t, h' m s ≠ h' m t := by
  classical
  rw [← dep_iff_nonconst f i a b c h' hrep m]
  simp only [Jset, Finset.mem_filter] at hm
  convert hm.2

/-- One-coordinate split of the link. -/
lemma link_split_one {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (c : ℂ)
    (h' : Fin n → ZMod q → ℂ) (hrep : ∀ x, link f i a b x = c + ∑ j, h' j (x j))
    (j : Fin n) (hconst : ∀ m, m ≠ j → ∀ t, h' m t = h' m 0) (x : Pt q n) :
    link f i a b x = (c + ∑ m ∈ univ \ {j}, h' m 0) + h' j (x j) := by
  classical
  rw [hrep, ← Finset.sum_sdiff (Finset.subset_univ ({j} : Finset (Fin n))),
    Finset.sum_singleton, add_assoc]
  congr 2
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmj : m ≠ j := by simpa using hm
  exact hconst m hmj (x m)

/-- Two-coordinate split of the link. -/
lemma link_split_two {q n : ℕ} (f : Pt q n → ℂ) (i : Fin n) (a b : ZMod q) (c : ℂ)
    (h' : Fin n → ZMod q → ℂ) (hrep : ∀ x, link f i a b x = c + ∑ j, h' j (x j))
    (j k : Fin n) (hjk : j ≠ k) (hconst : ∀ m, m ≠ j → m ≠ k → ∀ t, h' m t = h' m 0)
    (x : Pt q n) :
    link f i a b x = (c + ∑ m ∈ univ \ {j, k}, h' m 0) + h' j (x j) + h' k (x k) := by
  classical
  rw [hrep, ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin n))),
    Finset.sum_pair hjk]
  have hrest : ∑ m ∈ univ \ {j, k}, h' m (x m) = ∑ m ∈ univ \ {j, k}, h' m 0 := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hm
    exact hconst m hm.1 hm.2 (x m)
  rw [hrest]
  ring

/-- `J = {j, k}`: the link vanishes exactly on `{σ(x j) = τ(x k)}`. -/
theorem support_two_coord {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f)
    (hd : DegLE2 f) (i j k : Fin n) (hjk : j ≠ k) (hji : j ≠ i) (hki : k ≠ i)
    (a b : ZMod q) (hJ : Jset f i a b = {j, k}) :
    ∃ (σ τ : ZMod q → Bool), (∃ s s', σ s ≠ σ s') ∧ (∃ t t', τ t ≠ τ t') ∧
      ∀ x, link f i a b x ≠ 0 ↔ (σ (x j) = τ (x k)) := by
  classical
  obtain ⟨c, h', hrep⟩ := link_additive f hd i a b
  have hp := nonconst_of_mem_J f i a b c h' hrep j (by rw [hJ]; simp)
  have hr := nonconst_of_mem_J f i a b c h' hrep k (by rw [hJ]; simp)
  have hconst : ∀ m, m ≠ j → m ≠ k → ∀ t, h' m t = h' m 0 := by
    intro m hmj hmk
    exact const_of_notMem_J f i a b c h' hrep m (by rw [hJ]; simp [hmj, hmk])
  set K : ℂ := c + ∑ m ∈ univ \ {j, k}, h' m 0 with hK
  have hsplit := link_split_two f i a b c h' hrep j k hjk hconst
  have hmem : ∀ s t, K + h' j s + h' k t ∈ ({-1, 0, 1} : Finset ℂ) := by
    intro s t
    have h1 := link_mem_three f hb i a b (setC (setC (0 : Pt q n) j s) k t)
    rw [hsplit] at h1
    have e1 : setC (setC (0 : Pt q n) j s) k t j = s := by
      simp [setC, hjk]
    have e2 : setC (setC (0 : Pt q n) j s) k t k = t := by
      simp [setC]
    rw [e1, e2] at h1
    exact h1
  obtain ⟨l, ν, γ, hγ, hc, hdj, hdk⟩ := two_coord_values hq (h' j) (h' k) K hmem hp hr
  have hγ0 : γ ≠ 0 := by rcases hγ with rfl | rfl <;> norm_num
  refine ⟨fun s => decide (h' j s = l + γ), fun t => decide (h' k t = ν + γ), ?_, ?_, ?_⟩
  · obtain ⟨s, s', hss⟩ := hp
    refine ⟨s, s', ?_⟩
    intro heq
    apply hss
    simp only [decide_eq_decide] at heq
    rcases hdj s with h1 | h1 <;> rcases hdj s' with h2 | h2
    · rw [h1, h2]
    · exfalso
      have := heq.mpr h2
      rw [h1] at this
      exact hγ0 (by linear_combination -this)
    · exfalso
      have := heq.mp h1
      rw [h2] at this
      exact hγ0 (by linear_combination -this)
    · rw [h1, h2]
  · obtain ⟨t, t', htt⟩ := hr
    refine ⟨t, t', ?_⟩
    intro heq
    apply htt
    simp only [decide_eq_decide] at heq
    rcases hdk t with h1 | h1 <;> rcases hdk t' with h2 | h2
    · rw [h1, h2]
    · exfalso
      have := heq.mpr h2
      rw [h1] at this
      exact hγ0 (by linear_combination -this)
    · exfalso
      have := heq.mp h1
      rw [h2] at this
      exact hγ0 (by linear_combination -this)
    · rw [h1, h2]
  · intro x
    have hx := hsplit x
    rw [← hK] at hx
    rw [hx]
    rcases hdj (x j) with h1 | h1 <;> rcases hdk (x k) with h2 | h2
    · -- both low: value K + l + ν = -γ
      have hnj : ¬ (h' j (x j) = l + γ) := by
        rw [h1]; intro h; exact hγ0 (by linear_combination -h)
      have hnk : ¬ (h' k (x k) = ν + γ) := by
        rw [h2]; intro h; exact hγ0 (by linear_combination -h)
      simp only [hnj, hnk, decide_false, iff_true]
      rw [h1, h2, hc]
      exact neg_ne_zero.mpr hγ0
    · have hnj : ¬ (h' j (x j) = l + γ) := by
        rw [h1]; intro h; exact hγ0 (by linear_combination -h)
      simp only [hnj, h2, decide_false, decide_true, Bool.false_eq_true, iff_false, not_not]
      rw [h1]
      linear_combination hc
    · have hnk : ¬ (h' k (x k) = ν + γ) := by
        rw [h2]; intro h; exact hγ0 (by linear_combination -h)
      simp only [hnk, h1, decide_false, decide_true, Bool.true_eq_false, iff_false, not_not]
      rw [h2]
      linear_combination hc
    · simp only [h1, h2, decide_true, iff_true]
      have : K + (l + γ) + (ν + γ) = γ := by linear_combination hc
      rw [this]
      exact hγ0

/-- `J = {j}`: the support is the cylinder `{x : x j ∈ S}` with `S` nonempty. -/
theorem support_single_coord {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f)
    (hd : DegLE2 f) (i j : Fin n) (hji : j ≠ i) (a b : ZMod q)
    (hJ : Jset f i a b = {j}) :
    ∃ S : Finset (ZMod q), S.Nonempty ∧ ∀ x, link f i a b x ≠ 0 ↔ x j ∈ S := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨c, h', hrep⟩ := link_additive f hd i a b
  have hp := nonconst_of_mem_J f i a b c h' hrep j (by rw [hJ]; simp)
  have hconst : ∀ m, m ≠ j → ∀ t, h' m t = h' m 0 := by
    intro m hmj
    exact const_of_notMem_J f i a b c h' hrep m (by rw [hJ]; simp [hmj])
  set K : ℂ := c + ∑ m ∈ univ \ {j}, h' m 0 with hK
  have hsplit := link_split_one f i a b c h' hrep j hconst
  refine ⟨univ.filter (fun s => K + h' j s ≠ 0), ?_, ?_⟩
  · obtain ⟨s, t, hst⟩ := hp
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h1 := hne (Finset.mem_univ s)
    have h2 := hne (Finset.mem_univ t)
    push Not at h1 h2
    exact hst (by linear_combination h1 - h2)
  · intro x
    rw [hsplit x, ← hK]
    simp
end R2Q
