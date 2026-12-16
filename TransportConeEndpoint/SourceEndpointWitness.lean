import TransportConeEndpoint.SourceEdgePositive
import TransportConeEndpoint.SourceTwoLevelTail
/-! Exact source endpoint membership of a two-level projection edge. -/

namespace QuantumTransportEndpoint

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceTwoLevel_mem_endpoint
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) :
    sourceTensorEdge P (1 - P) ∈ sourceEndpoint (H := H) := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp [mul_sub, sub_mul, hP]
  have hPQ : P * (1 - P) = 0 := by simp [mul_sub, hP]
  have hQP : (1 - P) * P = 0 := by simp [sub_mul, hP]
  have hQAdj : (1 - P).adjoint = 1 - P := by
    simp [hAdj, ContinuousLinearMap.adjoint_one]
  exact ⟨sourceTensorEdge_positive P (1 - P) hP hQ hPQ hQP hAdj hQAdj,
    sourceTwoLevel_tail P hP hAdj⟩

theorem sourceRankOneEdge_mem_endpoint
    (u : H) (hu : ‖u‖ = 1) :
    sourceTensorEdge (rankOne ℂ u u) (1 - rankOne ℂ u u) ∈
      sourceEndpoint (H := H) := by
  have hP : rankOne ℂ u u * rankOne ℂ u u = rankOne ℂ u u :=
    isIdempotentElem_rankOne_self hu
  have hAdj : (rankOne ℂ u u).adjoint = rankOne ℂ u u := by simp
  exact sourceTwoLevel_mem_endpoint (rankOne ℂ u u) hP hAdj

end QuantumTransportEndpoint
