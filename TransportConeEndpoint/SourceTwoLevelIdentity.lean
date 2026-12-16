import TransportConeEndpoint.SourceSpectralAlgebraic
import TransportConeEndpoint.SourceTwoLevelCost
/-! The exact two-level cost identity in the source spectral cone. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceG_twoLevel_eq_edge
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) (q : ℝ) (hq : 0 < q) :
    sourceG q (twoLevelData P hP hAdj) = sourceTensorEdge P (1 - P) := by
  rw [← sourceGAlgebraic_eq_sourceG]
  change (∑ i : Fin 2, ∑ j : Fin 2,
    (((|(![1, 0] i : ℝ) - ![1, 0] j| ^ q : ℝ) : ℂ) •
      TensorProduct.mapL (![P, 1 - P] i)
        (dualTranspose (![P, 1 - P] j)))).completion =
        sourceTensorEdge P (1 - P)
  simp only [Fin.sum_univ_two]
  norm_num [Real.zero_rpow hq.ne'] at *
  simpa only [sourceTensorEdge, completedTensorBlockEdge, tensorBlockEdge] using
    (sourceTensor_completion_congr (sourceTensor_two_level_sum
      (TensorProduct.mapL P (dualTranspose P))
      (TensorProduct.mapL P (dualTranspose (1 - P)))
      (TensorProduct.mapL (1 - P) (dualTranspose P))
      (TensorProduct.mapL (1 - P) (dualTranspose (1 - P)))))

end QuantumTransportEndpoint
