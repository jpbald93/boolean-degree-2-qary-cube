import R2Q.Seinsche

/-!
# Stage H: assembly — the graph bound `n ≤ max (q+1) 4`
-/

namespace R2Q

open scoped Classical

/-- Assembly: a connected `P₄`-free graph with maximum degree `≤ q` and at most two common
neighbours for every non-adjacent pair has at most `max (q+1) 4` vertices. -/
theorem assembly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (hV : 2 ≤ Fintype.card V)
    (hpre : G.Preconnected) (hp4 : P4Free G)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ q)
    (hcom : ∀ a₁ a₂ : V, a₁ ≠ a₂ → ¬ G.Adj a₁ a₂ →
      ((G.neighborFinset a₁) ∩ (G.neighborFinset a₂)).card ≤ 2) :
    Fintype.card V ≤ max (q + 1) 4 := by
  have hNe : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hS := seinsche G hV ⟨hpre⟩ hp4
  have hH : ¬ (Gᶜ).Preconnected := fun h => hS ⟨h⟩
  -- a vertex with no complement neighbour gives `n ≤ q + 1`
  have iso : ∀ v : V, (∀ w, ¬ (Gᶜ).Adj v w) → Fintype.card V ≤ max (q + 1) 4 := by
    intro v hv
    have hsub : Finset.univ.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [SimpleGraph.mem_neighborFinset]
      by_contra hne
      exact hv w ((SimpleGraph.compl_adj G v w).mpr ⟨fun h => hw.1 h.symm, hne⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
    have := hdeg v
    omega
  simp only [SimpleGraph.Preconnected, not_forall] at hH
  obtain ⟨x, y, hxy⟩ := hH
  by_cases hx : ∀ w, ¬ (Gᶜ).Adj x w
  · exact iso x hx
  by_cases hy : ∀ w, ¬ (Gᶜ).Adj y w
  · exact iso y hy
  push Not at hx hy
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  set A := Finset.univ.filter (fun v => (Gᶜ).Reachable x v) with hA
  set B := Finset.univ.filter (fun v => ¬ (Gᶜ).Reachable x v) with hB
  have hcard : A.card + B.card = Fintype.card V := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  -- no complement edge across the cut
  have cross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hn
    have hab : a ≠ b := by
      rintro rfl; exact hb ha
    exact hb (ha.trans ((SimpleGraph.compl_adj G a b).mpr ⟨hab, hn⟩).reachable)
  have hxA : x ∈ A := by simp [hA]
  have hcA : c ∈ A := by
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc.reachable
  have hyB : y ∈ B := by simp [hB, hxy]
  have hdB : d ∈ B := by
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact hxy (h.trans hd.symm.reachable)
  have hc' := (SimpleGraph.compl_adj G x c).mp hc
  have hd' := (SimpleGraph.compl_adj G y d).mp hd
  have hBle : B.card ≤ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hcom x c hc'.1 hc'.2)
    intro b hb
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨cross x hxA b hb, cross c hcA b hb⟩
  have hAle : A.card ≤ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hcom y d hd'.1 hd'.2)
    intro a ha
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨(cross a ha y hyB).symm, (cross a ha d hdB).symm⟩
  omega

end R2Q
