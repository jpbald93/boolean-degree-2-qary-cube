import R2Q.NoP4

/-!
# Stage F1: Seinsche's theorem

A connected `P₄`-free graph on at least two vertices has a disconnected complement.

Proof: connectivity is recast as a crossing-edge condition `ConnOn G S` on a finset `S`.
By induction on `|S|` we show that `G` and `Gᶜ` cannot both be connected on `S` (`|S| ≥ 2`):
remove a vertex `v`; by induction `S \ {v}` is disconnected in `G` or in `Gᶜ`, and the
self-complementarity of `P₄` reduces both cases to `key`, which builds an induced `P₄`.
-/

namespace R2Q

/-- A graph is `P₄`-free: no four distinct vertices induce a path on four vertices. -/
def P4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c d : V, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

namespace Seinsche

variable {V : Type*}

/-- `P₄` is self-complementary. -/
lemma p4Free_compl {G : SimpleGraph V} (h : P4Free G) : P4Free Gᶜ := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, had, hbd, e1, e2, e3, n1, n2, n3⟩
  simp only [SimpleGraph.compl_adj, not_and, not_not] at e1 e2 e3 n1 n2 n3
  apply h
  refine ⟨b, d, a, c, hbd, had.symm, hac, hab.symm, hbc, hcd.symm,
    (n3 hbd), (n2 had).symm, (n1 hac), ?_, ?_, ?_⟩
  · exact fun h' => e1.2 h'.symm
  · exact e2.2
  · exact fun h' => e3.2 h'.symm

/-- Connectivity on a finset, as a crossing-edge condition. -/
def ConnOn [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → (S \ T).Nonempty → ∃ u ∈ T, ∃ w ∈ S \ T, G.Adj u w

lemma cross_of_walk {G : SimpleGraph V} (T : Finset V) :
    ∀ {u w : V} (_ : G.Walk u w), u ∈ T → w ∉ T → ∃ a ∈ T, ∃ b, b ∉ T ∧ G.Adj a b
  | _, _, .nil, hu, hw => absurd hu hw
  | _, _, .cons (v := m) h p, hu, hw => by
    by_cases hm : m ∈ T
    · exact cross_of_walk T p hm hw
    · exact ⟨_, hu, m, hm, h⟩

lemma connOn_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : G.Preconnected) :
    ConnOn G Finset.univ := by
  intro T _ ⟨u, hu⟩ ⟨w, hw⟩
  have hw' : w ∉ T := (Finset.mem_sdiff.mp hw).2
  obtain ⟨p⟩ := h u w
  obtain ⟨a, ha, b, hb, hab⟩ := cross_of_walk T p hu hw'
  exact ⟨a, ha, b, by simp [hb], hab⟩

/-- The core configuration, with the `G`-neighbour `w` of `v` lying in `A`. -/
lemma key' [DecidableEq V] {G : SimpleGraph V} (hp : P4Free G) {S : Finset V} {v : V}
    (hGc : ConnOn Gᶜ S) {A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ S) (hvA : v ∉ A)
    (hvB : v ∉ B) (hvS : v ∈ S) (hcov : ∀ z ∈ S, z = v ∨ z ∈ A ∨ z ∈ B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hBne : B.Nonempty)
    {w : V} (hwA : w ∈ A) (hvw : G.Adj v w) : False := by
  classical
  -- a complement neighbour of `v` in `B`
  obtain ⟨b, hb, z, hz, hbz⟩ := hGc B hB hBne ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hvB⟩⟩
  rw [Finset.mem_sdiff] at hz
  have hzv : z = v := by
    rcases hcov z hz.1 with h | h | h
    · exact h
    · exact absurd (hAB z h b hb).symm ((SimpleGraph.compl_adj G b z).mp hbz).2
    · exact absurd h hz.2
  subst hzv
  rw [SimpleGraph.compl_adj] at hbz
  -- the `G`-neighbours of `v` in `A`
  set A1 := A.filter (G.Adj z) with hA1
  have hA1S : A1 ⊆ S := fun x hx => hA (Finset.mem_filter.mp hx).1
  obtain ⟨a1, ha1, a2, ha2, h12⟩ := hGc A1 hA1S ⟨w, Finset.mem_filter.mpr ⟨hwA, hvw⟩⟩
    ⟨z, Finset.mem_sdiff.mpr ⟨hvS, fun h => hvA (Finset.mem_filter.mp h).1⟩⟩
  rw [Finset.mem_sdiff] at ha2
  rw [SimpleGraph.compl_adj] at h12
  obtain ⟨ha1A, hza1⟩ := Finset.mem_filter.mp ha1
  have ha2v : a2 ≠ z := by rintro rfl; exact h12.2 hza1.symm
  have ha2B : a2 ∉ B := fun h => h12.2 (hAB a1 ha1A a2 h)
  have ha2A : a2 ∈ A := by
    rcases hcov a2 ha2.1 with h | h | h
    · exact absurd h ha2v
    · exact h
    · exact absurd h ha2B
  have hza2 : ¬ G.Adj z a2 := fun h => ha2.2 (Finset.mem_filter.mpr ⟨ha2A, h⟩)
  have e2 : G.Adj a1 b := hAB a1 ha1A b hb
  have e3 : G.Adj b a2 := (hAB a2 ha2A b hb).symm
  apply hp
  exact ⟨z, a1, b, a2, hza1.ne, e2.ne, e3.ne, hbz.1.symm, ha2v.symm, h12.1,
    hza1, e2, e3, fun h => hbz.2 h.symm, hza2, h12.2⟩

/-- The core configuration: `S \ {v} = A ∪ B` with `A`, `B` nonempty and completely joined. -/
lemma key [DecidableEq V] {G : SimpleGraph V} (hp : P4Free G) {S : Finset V} {v : V}
    (hG : ConnOn G S) (hGc : ConnOn Gᶜ S) {A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ S)
    (hvA : v ∉ A) (hvB : v ∉ B)
    (hvS : v ∈ S) (hcov : ∀ z ∈ S, z = v ∨ z ∈ A ∨ z ∈ B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hAne : A.Nonempty) (hBne : B.Nonempty) : False := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨u, hu, w, hw, hvw⟩ := hG {v} (by simpa using hvS) ⟨v, by simp⟩
    ⟨a0, Finset.mem_sdiff.mpr ⟨hA ha0, fun h => hvA (Finset.mem_singleton.mp h ▸ ha0)⟩⟩
  rw [Finset.mem_singleton] at hu
  subst hu
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
  rcases hcov w hw.1 with h | h | h
  · exact absurd h hw.2
  · exact key' hp hGc hA hB hvA hvB hvS hcov hAB hBne h hvw
  · exact key' hp hGc hB hA hvB hvA hvS (fun z hz => by
      rcases hcov z hz with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')) (fun b hb a ha => (hAB a ha b hb).symm) ⟨a0, ha0⟩ h hvw

/-- `G` and `Gᶜ` are never both connected on a finset of size at least two. -/
theorem not_both [DecidableEq V] {G : SimpleGraph V} (hp : P4Free G) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → 2 ≤ n → ConnOn G S → ConnOn Gᶜ S → False := by
  intro n
  induction n with
  | zero => intro S _ h; omega
  | succ n ih =>
    intro S hcard h2 hG hGc
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : S.card = 2 := by omega
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp this
      have hT : ({x} : Finset V) ⊆ {x, y} := by simp
      have hne : (({x, y} : Finset V) \ {x}).Nonempty := ⟨y, by simp [hxy.symm]⟩
      obtain ⟨u, hu, w, hw, h1⟩ := hG {x} hT ⟨x, by simp⟩ hne
      obtain ⟨u', hu', w', hw', h1'⟩ := hGc {x} hT ⟨x, by simp⟩ hne
      simp only [Finset.mem_singleton] at hu hu'
      have hw2 : w = y := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw; tauto
      have hw2' : w' = y := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw'; tauto
      subst hu hu' hw2 hw2'
      rw [SimpleGraph.compl_adj] at h1'
      exact h1'.2 h1
    · obtain ⟨v, hv⟩ : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      set S' := S.erase v with hS'
      have hS'c : S'.card = n := by rw [Finset.card_erase_of_mem hv]; omega
      have hS'S : S' ⊆ S := Finset.erase_subset v S
      have hvS' : v ∉ S' := Finset.notMem_erase v S
      have hcov : ∀ T ⊆ S', ∀ z ∈ S, z = v ∨ z ∈ T ∨ z ∈ S' \ T := by
        intro T _ z hz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · have : z ∈ S' := Finset.mem_erase.mpr ⟨hzv, hz⟩
          by_cases hzT : z ∈ T
          · exact Or.inr (Or.inl hzT)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨this, hzT⟩))
      by_cases h1 : ConnOn G S'
      · by_cases h2 : ConnOn Gᶜ S'
        · exact ih S' hS'c hn h1 h2
        · simp only [ConnOn, not_forall, not_exists, not_and] at h2
          obtain ⟨T, hT, hTne, hTc, hno⟩ := h2
          refine key hp hG hGc (A := T) (B := S' \ T) (fun x hx => hS'S (hT hx))
            (fun x hx => hS'S (Finset.mem_sdiff.mp hx).1) (fun h => hvS' (hT h))
            (fun h => hvS' (Finset.mem_sdiff.mp h).1) hv (hcov T hT) ?_ hTne hTc
          intro a ha b hb
          by_contra hab
          refine hno a ha b hb ?_
          rw [SimpleGraph.compl_adj]
          exact ⟨fun h => (Finset.mem_sdiff.mp (h ▸ hb)).2 ha, hab⟩
      · simp only [ConnOn, not_forall, not_exists, not_and] at h1
        obtain ⟨T, hT, hTne, hTc, hno⟩ := h1
        have hGcc : ConnOn Gᶜᶜ S := by rw [compl_compl]; exact hG
        refine key (p4Free_compl hp) hGc hGcc (A := T) (B := S' \ T) (fun x hx => hS'S (hT hx))
          (fun x hx => hS'S (Finset.mem_sdiff.mp hx).1) (fun h => hvS' (hT h))
          (fun h => hvS' (Finset.mem_sdiff.mp h).1) hv (hcov T hT) ?_ hTne hTc
        intro a ha b hb
        rw [SimpleGraph.compl_adj]
        exact ⟨fun h => (Finset.mem_sdiff.mp (h ▸ hb)).2 ha, hno a ha b hb⟩

end Seinsche

open Seinsche in
/-- **Seinsche.** A connected `P₄`-free graph on at least two vertices has a disconnected
complement. -/
theorem seinsche {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected) (hp4 : P4Free G) :
    ¬ (Gᶜ).Connected := by
  intro hc
  exact not_both hp4 _ Finset.univ rfl hV (connOn_univ hconn.preconnected)
    (connOn_univ hc.preconnected)

end R2Q
