import TransportConeEndpoint.SourceRankOneWitness
import TransportConeEndpoint.FiniteRankEdgeCone
/-! The literal rank-two orthogonal-pair cone on the source completed tensor. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

abbrev sourceHilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  Completion (H ⊗[ℂ] StrongDual ℂ H)

noncomputable def sourceTensorVector (u v : H) : sourceHilbert H :=
  ((u ⊗ₜ[ℂ] InnerProductSpace.toDual ℂ H v :
    H ⊗[ℂ] StrongDual ℂ H) : sourceHilbert H)

noncomputable def sourceOrthPairCost (u v : H) :
    sourceHilbert H →L[ℂ] sourceHilbert H :=
  rankOne ℂ (sourceTensorVector u v) (sourceTensorVector u v) +
    rankOne ℂ (sourceTensorVector v u) (sourceTensorVector v u)

def isOrthogonalUnitPair (u v : H) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0

def sourceOrthPairCone : Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {F | ∃ (s : Finset (H × H)) (c : H × H → ℝ),
    (∀ p ∈ s, 0 ≤ c p ∧ isOrthogonalUnitPair p.1 p.2) ∧
    F = ∑ p ∈ s, (c p : ℂ) • sourceOrthPairCost p.1 p.2}

theorem zero_mem_sourceOrthPairCone :
    (0 : sourceHilbert H →L[ℂ] sourceHilbert H) ∈
      sourceOrthPairCone (H := H) := by
  classical
  refine ⟨∅, fun _ => 0, ?_, ?_⟩
  · simp
  · simp

theorem compact_sourceOrthPairCost (u v : H) :
    IsCompactOperator (sourceOrthPairCost u v) := by
  unfold sourceOrthPairCost
  have h₁ : IsCompactOperator
      (rankOne ℂ (sourceTensorVector u v) (sourceTensorVector u v)) :=
    compact_of_finite_dimensional_range _ (finite_range_rankOne _ _)
  have h₂ : IsCompactOperator
      (rankOne ℂ (sourceTensorVector v u) (sourceTensorVector v u)) :=
    compact_of_finite_dimensional_range _ (finite_range_rankOne _ _)
  exact h₁.add h₂

theorem compact_of_mem_sourceOrthPairCone
    {F : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hF : F ∈ sourceOrthPairCone (H := H)) :
    IsCompactOperator F := by
  classical
  obtain ⟨s, c, _, rfl⟩ := hF
  have hSum (t : Finset (H × H)) :
      IsCompactOperator
        ((∑ p ∈ t, (c p : ℂ) • sourceOrthPairCost p.1 p.2 :
          sourceHilbert H →L[ℂ] sourceHilbert H) :
          sourceHilbert H → sourceHilbert H) := by
    induction t using Finset.induction_on with
    | empty => simpa using
        (isCompactOperator_zero : IsCompactOperator
          (0 : sourceHilbert H →L[ℂ] sourceHilbert H))
    | @insert p t hp ih =>
        rw [Finset.sum_insert hp]
        exact (compact_sourceOrthPairCost p.1 p.2).smul (c p : ℂ) |>.add ih
  exact hSum s

end QuantumTransportEndpoint
