import TransportConeEndpoint.SourceRankOneDistance
import TransportConeEndpoint.SourceTwoLevelIdentity
import TransportConeEndpoint.SourceEdgePositive
import TransportConeEndpoint.SourceEndpointClosed
import TransportConeEndpoint.SourceOrthPairLiteralBridge
/-! The source's unweighted finite-observable cone and non-strict endpoint tail.
These definitions make the two harmless-looking presentation differences in
`SourceEndpointDefinitions` explicit in the final theorem statement. -/

namespace QuantumTransportEndpoint

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Finite sums of spectral costs, with one observable per summand. -/
def sourceUnweightedFiniteOrderCone (q : ℝ) :
    Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {C | ∃ n : ℕ, ∃ A : Fin n → FiniteSpectralData H,
    C = ∑ i : Fin n, sourceG q (A i)}

/-- BPTV Eq. (28): non-strict norm error and an unweighted finite cost set. -/
def sourceLiteralEndpoint : Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {C | sourcePositive C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      ∃ B ∈ sourceUnweightedFiniteOrderCone (H := H) q, ‖C - B‖ ≤ ε}

theorem sourceTwoLevel_mem_unweightedFiniteOrderCone
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) (q : ℝ) (hq : 0 < q) :
    sourceTensorEdge P (1 - P) ∈
      sourceUnweightedFiniteOrderCone (H := H) q := by
  refine ⟨1, ![twoLevelData P hP hAdj], ?_⟩
  simpa [sourceG_twoLevel_eq_edge P hP hAdj q hq]

theorem sourceTwoLevel_mem_literalEndpoint
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) :
    sourceTensorEdge P (1 - P) ∈ sourceLiteralEndpoint (H := H) := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp [mul_sub, sub_mul, hP]
  have hPQ : P * (1 - P) = 0 := by simp [mul_sub, hP]
  have hQP : (1 - P) * P = 0 := by simp [sub_mul, hP]
  have hQAdj : (1 - P).adjoint = 1 - P := by
    simp [hAdj, ContinuousLinearMap.adjoint_one]
  refine ⟨sourceTensorEdge_positive P (1 - P) hP hQ hPQ hQP hAdj hQAdj, ?_⟩
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro q hq
  refine ⟨sourceTensorEdge P (1 - P),
    sourceTwoLevel_mem_unweightedFiniteOrderCone P hP hAdj q
      (lt_of_lt_of_le (by norm_num) hq), ?_⟩
  simpa using (le_of_lt hε)

theorem sourceRankOneEdge_mem_literalEndpoint
    (u : H) (hu : ‖u‖ = 1) :
    sourceRankOneEdge u ∈ sourceLiteralEndpoint (H := H) := by
  have hP : rankOne ℂ u u * rankOne ℂ u u = rankOne ℂ u u :=
    isIdempotentElem_rankOne_self hu
  have hAdj : (rankOne ℂ u u).adjoint = rankOne ℂ u u := by simp
  exact sourceTwoLevel_mem_literalEndpoint (rankOne ℂ u u) hP hAdj

theorem sourceOrthPairConeLiteral_closure_compact
    {F : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hF : F ∈ closure (sourceOrthPairConeLiteral (H := H))) :
    IsCompactOperator F := by
  apply sourceOrthPairCone_closure_compact
  simpa only [sourceOrthPairCone_eq_literal (H := H)] using hF

theorem sourceLiteralEndpoint_isClosed :
    IsClosed (sourceLiteralEndpoint (H := H)) := by
  apply isClosed_of_closure_subset
  intro C hC
  have hPositive : sourcePositive C := by
    have hSub : sourceLiteralEndpoint (H := H) ⊆
        {T : sourceHilbert H →L[ℂ] sourceHilbert H | sourcePositive T} := by
      intro T hT
      exact hT.1
    exact sourcePositive_isClosed.closure_subset (closure_mono hSub hC)
  refine ⟨hPositive, ?_⟩
  intro ε hε
  obtain ⟨D, hD, hCD⟩ := (Metric.mem_closure_iff.mp hC)
    (ε / 2) (by positivity)
  obtain ⟨q₀, hq₀, hTail⟩ := hD.2 (ε / 2) (by positivity)
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq
  obtain ⟨B, hB, hDB⟩ := hTail q hq
  refine ⟨B, hB, ?_⟩
  have hCD' : ‖C - D‖ < ε / 2 := by simpa only [dist_eq_norm] using hCD
  have hCB : ‖C - B‖ ≤ ‖C - D‖ + ‖D - B‖ := by
    calc
      ‖C - B‖ = ‖(C - D) + (D - B)‖ := by congr 1; abel
      _ ≤ ‖C - D‖ + ‖D - B‖ := norm_add_le _ _
  linarith

theorem sourceLiteralEndpoint_ne_closed_orthPairCone
    (hInfinite : ¬ FiniteDimensional ℂ H) :
    sourceLiteralEndpoint (H := H) ≠
      closure (sourceOrthPairConeLiteral (H := H)) := by
  obtain ⟨u, hu⟩ := exists_unit_vector_of_infinite_dim hInfinite
  intro hEq
  have hMem : sourceRankOneEdge u ∈ sourceLiteralEndpoint (H := H) :=
    sourceRankOneEdge_mem_literalEndpoint u hu
  have hNot : sourceRankOneEdge u ∉
      closure (sourceOrthPairConeLiteral (H := H)) := by
    simpa only [← sourceOrthPairCone_eq_literal (H := H)] using
      sourceRankOneEdge_not_mem_orthPairClosure hInfinite u hu
  exact hNot (hEq ▸ hMem)

theorem exists_sourceLiteralEndpoint_distance_one_from_orthPairClosure
    (hInfinite : ¬ FiniteDimensional ℂ H) :
    ∃ T : sourceHilbert H →L[ℂ] sourceHilbert H,
      T ∈ sourceLiteralEndpoint (H := H) ∧
      Metric.infDist T (closure (sourceOrthPairConeLiteral (H := H))) = 1 := by
  obtain ⟨u, hu⟩ := exists_unit_vector_of_infinite_dim hInfinite
  exact ⟨sourceRankOneEdge u, sourceRankOneEdge_mem_literalEndpoint u hu,
    by simpa only [← sourceOrthPairCone_eq_literal (H := H)] using
      sourceRankOneEdge_infDist_orthPairClosure_eq_one hInfinite u hu⟩

end QuantumTransportEndpoint
