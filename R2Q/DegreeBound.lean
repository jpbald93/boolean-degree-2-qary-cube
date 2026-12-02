import R2Q.Rows

/-!
# Stage C2: the degree bound `|N(i)| ≤ q`
-/

namespace R2Q

open Finset

variable {q n : ℕ}

/-- The set of triples `(j, s, t)` with `j ∈ N(i)` and the link between `s` and `t` depending on `j`. -/
noncomputable def trip [NeZero q] (f : Pt q n → ℂ) (i : Fin n) :
    Finset (Fin n × ZMod q × ZMod q) := by
  classical
  exact (univ : Finset (Fin n)).product (univ : Finset (ZMod q × ZMod q)) |>.filter
    (fun p => Dep f i p.2.1 p.2.2 p.1)

lemma mem_trip [NeZero q] (f : Pt q n → ℂ) (i : Fin n) (p : Fin n × ZMod q × ZMod q) :
    p ∈ trip f i ↔ Dep f i p.2.1 p.2.2 p.1 := by
  classical
  unfold trip
  simp only [Finset.mem_filter]
  constructor
  · intro h; convert h.2
  · intro h
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    convert h

/-- A link between equal values does not depend on anything. -/
lemma not_dep_self (f : Pt q n → ℂ) (i j : Fin n) (s : ZMod q) : ¬ Dep f i s s j := by
  rintro ⟨c, y, hne⟩
  simp [link, d1] at hne

open Classical in
lemma offdiag_card [NeZero q] :
    ((univ : Finset (ZMod q × ZMod q)).filter (fun u => u.1 ≠ u.2)).card = q * (q - 1) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod q × ZMod q)))
    (fun u => u.1 = u.2)
  have h2 : ((univ : Finset (ZMod q × ZMod q)).filter (fun u => u.1 = u.2)).card = q := by
    have : ((univ : Finset (ZMod q × ZMod q)).filter (fun u => u.1 = u.2)) =
        (univ : Finset (ZMod q)).map ⟨fun a => (a, a), fun a b h => by
          simpa using congrArg Prod.fst h⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro rfl; exact ⟨a, rfl⟩
      · rintro ⟨c, hc⟩
        have h1 := congrArg Prod.fst hc
        have h2 := congrArg Prod.snd hc
        exact h1.symm.trans h2
    rw [this, Finset.card_map, Finset.card_univ, ZMod.card]
  rw [h2, Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
  have h3 : q * (q - 1) = q * q - q := Nat.mul_sub_one q q
  rw [h3]
  have := h1
  simp only [ne_eq]
  omega

/-- Upper bound: two neighbours per ordered pair of values, non-diagonal pairs only. -/
lemma trip_card_le [NeZero q] (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f) (i : Fin n) :
    (trip f i).card ≤ 2 * (q * (q - 1)) := by
  classical
  set D : Finset (ZMod q × ZMod q) := (univ : Finset (ZMod q × ZMod q)).filter
    (fun u => u.1 ≠ u.2) with hD
  have hmaps : ∀ p ∈ trip f i, p.2 ∈ D := by
    intro p hp
    rw [mem_trip] at hp
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    obtain ⟨a, b⟩ := p.2
    exact not_dep_self f i p.1 p.2.1 (heq ▸ hp)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ u ∈ D, ((trip f i).filter (fun p => p.2 = u)).card ≤ 2 := by
    intro u _
    refine le_trans ?_ (card_J_le_two f hb hd i u.1 u.2)
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [mem_trip, hp2] at hp1
      simp only [Finset.mem_coe, Jset, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hp1
    · intro p hp p' hp' h
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hp'
      exact Prod.ext h (hp.2.trans hp'.2.symm)
  calc ∑ u ∈ D, ((trip f i).filter (fun p => p.2 = u)).card
      ≤ ∑ _u ∈ D, 2 := Finset.sum_le_sum hfib
    _ = 2 * (q * (q - 1)) := by
      rw [Finset.sum_const, smul_eq_mul, hD, offdiag_card, Nat.mul_comm]

open Classical in
/-- Lower bound: every neighbour separates at least `q - 1` pairs. -/
lemma trip_card_ge [NeZero q] (hq : 2 ≤ q) (f : Pt q n → ℂ) (i : Fin n) :
    ((univ : Finset (Fin n)).filter (fun j => Adj f i j)).card * (2 * (q - 1)) ≤
      (trip f i).card := by
  classical
  set N := (univ : Finset (Fin n)).filter (fun j => Adj f i j) with hN
  have hmaps : ∀ p ∈ trip f i, p.1 ∈ N := by
    intro p hp
    rw [mem_trip] at hp
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and]
    exact dep_adj f i p.1 p.2.1 p.2.2 hp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ j ∈ N, 2 * (q - 1) ≤ ((trip f i).filter (fun p => p.1 = j)).card := by
    intro j hj
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have key := sep_count_of_adj hq f i j hj
    refine le_trans (le_of_eq_of_le ?_ key) ?_
    · rfl
    · refine Finset.card_le_card_of_injOn (fun u => (j, u)) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_coe, Finset.mem_filter, mem_trip, and_true]
        exact hu
      · intro u _ u' _ h
        exact (Prod.mk.inj h).2
  calc N.card * (2 * (q - 1)) = ∑ _j ∈ N, 2 * (q - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ N, ((trip f i).filter (fun p => p.1 = j)).card := Finset.sum_le_sum hfib

open Classical in
/-- **Stage C2 result.** Every vertex of the interaction graph has degree at most `q`. -/
theorem adj_card_le {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (i : Fin n) :
    ((univ : Finset (Fin n)).filter (fun j => Adj f i j)).card ≤ q := by
  classical
  have : NeZero q := ⟨by omega⟩
  have h1 := trip_card_ge hq f i
  have h2 := trip_card_le f hb hd i
  have hpos : 0 < 2 * (q - 1) := by omega
  have h3 : ((univ : Finset (Fin n)).filter (fun j => Adj f i j)).card * (2 * (q - 1)) ≤
      q * (2 * (q - 1)) := by
    calc _ ≤ (trip f i).card := by convert h1
      _ ≤ 2 * (q * (q - 1)) := h2
      _ = q * (2 * (q - 1)) := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

end R2Q
