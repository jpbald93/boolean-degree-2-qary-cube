import R2Q.Statements
import R2Q.Assembly
import R2Q.CommonNeighbours
import R2Q.Graph
import R2Q.NoP4

namespace R2Q

open Finset

variable {q n : ℕ}

/-- **Theorem.** A Boolean function of degree at most two on the `q`-ary cube has
at most `max (q+1) 4` relevant variables. -/
theorem main_bound (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f) :
    nrel f ≤ max (q + 1) 4 := by
  have hcard : nrel f = Fintype.card {i : Fin n // Relevant f i} := by
    classical
    unfold nrel
    exact (Fintype.card_of_subtype _ (fun i => by simp)).symm
  rw [hcard]
  by_cases h1 : Fintype.card {i : Fin n // Relevant f i} ≤ 1
  · have : 3 ≤ max (q + 1) 4 := by omega
    omega
  have hV : 2 ≤ Fintype.card {i : Fin n // Relevant f i} := by omega
  have hdeg : ∀ v : {i : Fin n // Relevant f i}, ((Grel f).neighborFinset v).card ≤ q := by
    intro v
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact grel_degree_le hq f hb hd v
  have hcom : ∀ a₁ a₂ : {i : Fin n // Relevant f i}, a₁ ≠ a₂ → ¬ (Grel f).Adj a₁ a₂ →
      (((Grel f).neighborFinset a₁) ∩ ((Grel f).neighborFinset a₂)).card ≤ 2 := by
    intro a₁ a₂ hne hnadj
    have hne' : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
    have key := common_adj_card_le hq f hb hd a₁.1 a₂.1 hne' hnadj
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val ?_ ?_) key
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset] at hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hj
    · intro x _ y _ h
      exact Subtype.ext h
  exact assembly (Grel f) q hV (grel_connected hq f hb hd) (no_p4_grel hq f hb hd) hdeg hcom

end R2Q
