import TransportConeEndpoint.CompletedTensorBlockProjection
import TransportConeEndpoint.DualTranspose
/-! Source projection-block cost on the completed Hilbert tensor with the
conjugate factor represented by the strong dual. -/

namespace QuantumTransportEndpoint

open scoped TensorProduct
open UniformSpace InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable def sourceTensorEdge (P Q : H →L[ℂ] H) :
    Completion (H ⊗[ℂ] StrongDual ℂ H) →L[ℂ]
      Completion (H ⊗[ℂ] StrongDual ℂ H) :=
  completedTensorBlockEdge P Q (dualTranspose P) (dualTranspose Q)

theorem sourceTensorEdge_apply_simple (P Q : H →L[ℂ] H)
    (x y : H) :
    sourceTensorEdge P Q
      ((x ⊗ₜ[ℂ] InnerProductSpace.toDual ℂ H y :
          H ⊗[ℂ] StrongDual ℂ H) :
        Completion (H ⊗[ℂ] StrongDual ℂ H)) =
      ((P x ⊗ₜ[ℂ] InnerProductSpace.toDual ℂ H (Q.adjoint y) +
        Q x ⊗ₜ[ℂ] InnerProductSpace.toDual ℂ H (P.adjoint y) :
          H ⊗[ℂ] StrongDual ℂ H) :
        Completion (H ⊗[ℂ] StrongDual ℂ H)) := by
  rw [sourceTensorEdge, completedTensorBlockEdge_apply_simple]
  simp only [dualTranspose_toDual]

theorem sourceTensorEdge_idempotent (P Q : H →L[ℂ] H)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    sourceTensorEdge P Q * sourceTensorEdge P Q = sourceTensorEdge P Q := by
  have hPbar : dualTranspose P * dualTranspose P = dualTranspose P := by
    rw [← dualTranspose_mul, hP]
  have hQbar : dualTranspose Q * dualTranspose Q = dualTranspose Q := by
    rw [← dualTranspose_mul, hQ]
  have hPbarQbar : dualTranspose P * dualTranspose Q = 0 := by
    rw [← dualTranspose_mul, hQP, dualTranspose_zero]
  have hQbarPbar : dualTranspose Q * dualTranspose P = 0 := by
    rw [← dualTranspose_mul, hPQ, dualTranspose_zero]
  exact completedTensorBlockEdge_idempotent P Q
    (dualTranspose P) (dualTranspose Q) hP hQ hPbar hQbar
    hPQ hQP hPbarQbar hQbarPbar

theorem sourceTensorEdge_fixed_simple (P Q : H →L[ℂ] H)
    (x y : H) (hPx : P x = x) (hQx : Q x = 0)
    (hQy : Q.adjoint y = y) (hPy : P.adjoint y = 0) :
    sourceTensorEdge P Q
      ((x ⊗ₜ[ℂ] InnerProductSpace.toDual ℂ H y :
          H ⊗[ℂ] StrongDual ℂ H) :
        Completion (H ⊗[ℂ] StrongDual ℂ H)) =
      ((x ⊗ₜ[ℂ] InnerProductSpace.toDual ℂ H y :
          H ⊗[ℂ] StrongDual ℂ H) :
        Completion (H ⊗[ℂ] StrongDual ℂ H)) := by
  rw [sourceTensorEdge_apply_simple]
  simp [hPx, hQx, hQy, hPy]

end QuantumTransportEndpoint
