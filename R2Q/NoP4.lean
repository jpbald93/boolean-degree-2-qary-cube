import R2Q.Restrict
import R2Q.Disjoint

/-!
# Stage E2: no induced path on four vertices
-/

namespace R2Q

open Finset

/-- **Stage E2 result.** No induced path `u - i - j - v` on four vertices. -/
theorem no_p4 {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f)
    (u i j v : Fin n)
    (hui : u ≠ i) (huj : u ≠ j) (huv : u ≠ v) (hij : i ≠ j) (hiv : i ≠ v) (hjv : j ≠ v)
    (e1 : Adj f u i) (e2 : Adj f i j) (e3 : Adj f j v)
    (n1 : ¬ Adj f u j) (n2 : ¬ Adj f u v) (n3 : ¬ Adj f i v) : False := by
  classical
  set W : Finset (Fin n) := {u, i, j, v} with hW
  set g := restr f W (fun _ => 0) with hg
  have gb : IsBool g := restr_isBool f hb W _
  have gd : DegLE2 g := restr_degle2 f hd W _
  have mu : u ∈ W := by simp [hW]
  have mi : i ∈ W := by simp [hW]
  have mj : j ∈ W := by simp [hW]
  have mv : v ∈ W := by simp [hW]
  have g1 : Adj g u i := (restr_adj_iff f hd W _ mu mi).mpr e1
  have g3 : Adj g j v := (restr_adj_iff f hd W _ mj mv).mpr e3
  have m1 : ¬ Adj g u j := fun h => n1 ((restr_adj_iff f hd W _ mu mj).mp h)
  have m2 : ¬ Adj g u v := fun h => n2 ((restr_adj_iff f hd W _ mu mv).mp h)
  have m3 : ¬ Adj g i v := fun h => n3 ((restr_adj_iff f hd W _ mi mv).mp h)
  have ru : Relevant g u := relevant_of_adj g u i g1
  have rv : Relevant g v := relevant_of_adj g v j ((adj_comm g j v).mp g3)
  obtain ⟨w, huw, hvw⟩ := exists_common_neighbour g gb gd u v huv m2
    (act_nonempty g u ru) (act_nonempty g v rv)
  have hwW : w ∈ W := (restr_adj_mem f W _ huw).2
  rw [hW] at hwW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwW
  rcases hwW with rfl | rfl | rfl | rfl
  · exact not_adj_self g w huw
  · exact m3 ((adj_comm g v w).mp hvw)
  · exact m1 huw
  · exact not_adj_self g w hvw

/-- The same on the relevant-variable graph, in the shape Seinsche's theorem will need. -/
theorem no_p4_grel {q n : ℕ} (hq : 2 ≤ q) (f : Pt q n → ℂ) (hb : IsBool f) (hd : DegLE2 f) :
    ¬ ∃ (a b c d : {i : Fin n // Relevant f i}),
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d ∧
      (Grel f).Adj a b ∧ (Grel f).Adj b c ∧ (Grel f).Adj c d ∧
      ¬ (Grel f).Adj a c ∧ ¬ (Grel f).Adj a d ∧ ¬ (Grel f).Adj b d := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, had, hbd, e1, e2, e3, n1, n2, n3⟩
  exact no_p4 hq f hb hd a.1 b.1 c.1 d.1
    (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => had (Subtype.ext h))
    (fun h => hbc (Subtype.ext h)) (fun h => hbd (Subtype.ext h)) (fun h => hcd (Subtype.ext h))
    e1 e2 e3 n1 n2 n3

end R2Q
