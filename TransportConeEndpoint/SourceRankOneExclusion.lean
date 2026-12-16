import TransportConeEndpoint.SourceEndpointWitness
import TransportConeEndpoint.SourceClosedConeCompact
import TransportConeEndpoint.SourceRankOneWitness
import TransportConeEndpoint.SourceCompactEigen
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! Exclusion of the concrete two-level source cost from the literal
orthogonal unit-pair cone closure. -/

namespace QuantumTransportEndpoint

open InnerProductSpace Module End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable def sourceRankOneEdge (u : H) :
    sourceHilbert H →L[ℂ] sourceHilbert H :=
  sourceTensorEdge (rankOne ℂ u u) (1 - rankOne ℂ u u)

structure IsSourceRankOneEdge (T : sourceHilbert H →L[ℂ] sourceHilbert H)
    (u : H) : Prop where
  eq : T = sourceRankOneEdge u

theorem sourceRankOneEdge_excluded_of_eq
    (hInfinite : ¬ FiniteDimensional ℂ H) (u : H) (hu : ‖u‖ = 1)
    (T : sourceHilbert H →L[ℂ] sourceHilbert H)
    (hT : IsSourceRankOneEdge T u) :
    T ∉ closure (sourceOrthPairCone (H := H)) := by
  intro hClosure
  have hInfiniteEigen : ¬ FiniteDimensional ℂ
      (eigenspace T.toLinearMap (1 : ℂ)) :=
    by
      rw [hT.eq]
      exact sourceTensorEdge_rankOne_infinite_one_eigenspace hInfinite u hu
  have hCompact : IsCompactOperator T := sourceOrthPairCone_closure_compact hClosure
  exact hInfiniteEigen (sourceCompact_finite_one_eigenspace T hCompact)

theorem sourceRankOneEdge_not_mem_orthPairClosure
    (hInfinite : ¬ FiniteDimensional ℂ H) (u : H) (hu : ‖u‖ = 1) :
    sourceRankOneEdge u ∉ closure (sourceOrthPairCone (H := H)) :=
  sourceRankOneEdge_excluded_of_eq hInfinite u hu (sourceRankOneEdge u) ⟨rfl⟩

theorem exists_sourceEndpoint_outside_orthPairClosure
    (hInfinite : ¬ FiniteDimensional ℂ H) (u : H) (hu : ‖u‖ = 1) :
    ∃ T : sourceHilbert H →L[ℂ] sourceHilbert H,
      T ∈ sourceEndpoint (H := H) ∧
        T ∉ closure (sourceOrthPairCone (H := H)) := by
  refine ⟨sourceRankOneEdge u, ?_, ?_⟩
  · exact sourceRankOneEdge_mem_endpoint u hu
  · exact sourceRankOneEdge_not_mem_orthPairClosure hInfinite u hu

theorem exists_unit_vector_of_infinite_dim
    (hInfinite : ¬ FiniteDimensional ℂ H) :
    ∃ u : H, ‖u‖ = 1 := by
  haveI : Nontrivial H := by
    by_contra h
    letI : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
    exact hInfinite inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨(‖x‖⁻¹ : ℂ) • x, norm_smul_inv_norm hx⟩

theorem sourceEndpoint_ne_closed_orthPairCone
    (hInfinite : ¬ FiniteDimensional ℂ H) :
    sourceEndpoint (H := H) ≠ closure (sourceOrthPairCone (H := H)) := by
  obtain ⟨u, hu⟩ := exists_unit_vector_of_infinite_dim hInfinite
  obtain ⟨T, hT, hNot⟩ := exists_sourceEndpoint_outside_orthPairClosure hInfinite u hu
  intro hEq
  apply hNot
  simpa only [hEq] using hT

end QuantumTransportEndpoint
