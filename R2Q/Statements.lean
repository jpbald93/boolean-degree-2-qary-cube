import R2Q.Defs

namespace R2Q

/-- The number of relevant variables of `f`. -/
noncomputable def nrel (f : Pt q n → ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => Relevant f i)).card

end R2Q
