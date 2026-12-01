import PEqualNP.MetaComplexity.Helpers.EdgeUpperMono
import PEqualNP.MetaComplexity.Helpers.EdgeFnFinal

/-! Exact circuit size for a disjunction of variables and quadratic graph terms.
An edge incident with a disjunct variable is absorbed by that variable. Hence
the structural conditions and the minimum cover concern only the residual graph. -/

namespace PEqualNP.MetaComplexity.EdgeOrExact

open PEqualNP.CircuitLowerBounds Helpers.EdgeUpperMono

variable {n : ℕ}

/-- Keep the input labels, deleting exactly the edges meeting a variable in A. -/
def residual (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∉ A ∧ j ∉ A
  symm := ⟨fun _ _ ⟨h, hi, hj⟩ => ⟨h.symm, hj, hi⟩⟩
  loopless := ⟨fun i h => G.loopless.irrefl i h.1⟩

open Classical in
noncomputable def edgeOr (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (x : Fin n → Bool) : Bool :=
  @decide ((∃ a ∈ A, x a = true) ∨ ∃ i j, G.Adj i j ∧ x i = true ∧ x j = true)
    (Classical.propDecidable _)

theorem absorb (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    edgeOr G A = edgeOr (residual G A) A := by
  funext x
  unfold edgeOr
  rw [decide_eq_decide]
  constructor
  · rintro (ha | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ha
    · by_cases hia : i ∈ A
      · exact Or.inl ⟨i, hia, hi⟩
      by_cases hja : j ∈ A
      · exact Or.inl ⟨j, hja, hj⟩
      exact Or.inr ⟨i, j, ⟨hij, hia, hja⟩, hi, hj⟩
  · rintro (ha | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨i, j, hij.1, hi, hj⟩

/-- Any cover gives a monotone construction, also when there are no edges. -/
theorem upper (G : SimpleGraph (Fin n)) (A T : Finset (Fin n))
    (live : A.Nonempty ∨ ∃ i j, G.Adj i j)
    (cover : ∀ i j, G.Adj i j → i ∈ T ∨ j ∈ T) :
    ∃ D : Circuit, FanInTwo D ∧ (∀ g ∈ D.gates, g.op ≠ GateOp.not) ∧
      circuitFun n D = edgeOr G A ∧ D.size + 1 ≤ A.card + G.edgeSet.ncard + T.card := by
  classical
  have card : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  by_cases he : ∃ i j, G.Adj i j
  · have edges := bld_graph n G T he cover
    obtain ⟨i, j, hij⟩ := he
    have hn : G.edgeFinset.Nonempty := ⟨s(i,j), by simpa using hij⟩
    have hp := hn.card_pos
    by_cases ha : A.Nonempty
    · have ap := ha.card_pos
      obtain ⟨D, hd, hm, hf, hs⟩ := bld_circuit (bld_or (bld_anyFinset A ha) edges)
      refine ⟨D, hd, hm, hf.trans ?_, by omega⟩
      funext x
      simp [edgeOr]
    · obtain ⟨D, hd, hm, hf, hs⟩ := bld_circuit edges
      refine ⟨D, hd, hm, hf.trans ?_, by omega⟩
      have hA := Finset.not_nonempty_iff_eq_empty.mp ha
      funext x
      simp [edgeOr, hA]
  · have ha := live.resolve_right he
    have ap := ha.card_pos
    obtain ⟨D, hd, hm, hf, hs⟩ := bld_circuit (bld_anyFinset A ha)
    refine ⟨D, hd, hm, hf.trans ?_, by omega⟩
    funext x
    simp only [edgeOr, decide_eq_decide]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨i, j, hij, _⟩ => (he ⟨i,j,hij⟩).elim)⟩

/-- A minimum residual cover determines the exact budget, attained without NOT.
The lower bound quantifies over all fan-in-two circuits, including ones using NOT. -/
theorem exact_size (G : SimpleGraph (Fin n)) (A T : Finset (Fin n)) :
    let H := residual G A
    (∀ v (c : H.Walk v v), c.IsCycle → 7 ≤ c.length) →
    (∀ u v, u ≠ v → 3 ≤ (H.neighborSet u).ncard → 3 ≤ (H.neighborSet v).ncard →
      ∀ p : H.Walk u v, 7 ≤ p.length) →
    (A.Nonempty ∨ ∃ i j, H.Adj i j) →
    (∀ i j, H.Adj i j → i ∈ T ∨ j ∈ T) →
    (∀ S : Finset (Fin n), (∀ i j, H.Adj i j → i ∈ S ∨ j ∈ S) → T.card ≤ S.card) →
    ∃ D : Circuit, FanInTwo D ∧ (∀ g ∈ D.gates, g.op ≠ GateOp.not) ∧
      circuitFun n D = edgeOr G A ∧ D.size + 1 = A.card + H.edgeSet.ncard + T.card ∧
      ∀ s, HasCircuitSize n (edgeOr G A) s → D.size ≤ s := by
  dsimp only
  intro cycles hubs live cover minimum
  rw [absorb G A]
  obtain ⟨D, hd, hm, hf, hs⟩ := upper _ A T live cover
  have bound : ∀ s, HasCircuitSize n (edgeOr (residual G A) A) s →
      A.card + (residual G A).edgeSet.ncard + T.card ≤ s + 1 := fun s =>
    EdgeFn.stmtLB_final n T.card s _ A cycles hubs (fun _ _ h => h.2.1) live minimum
  have lb := bound D.size ⟨D, hd, le_rfl, congrFun hf⟩
  exact ⟨D, hd, hm, hf, by omega, fun s h => by have := bound s h; omega⟩

end PEqualNP.MetaComplexity.EdgeOrExact
