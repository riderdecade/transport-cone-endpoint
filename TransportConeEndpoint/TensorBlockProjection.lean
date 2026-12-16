import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The two-block transport operator is idempotent already on the algebraic
Hilbert tensor product. Extension to its completion and source endpoint
membership remain separate formalization steps. -/

namespace QuantumTransportEndpoint

open scoped TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def tensorBlockEdge
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F) :
    (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F) :=
  TensorProduct.mapL P Qbar + TensorProduct.mapL Q Pbar

theorem tensorBlockEdge_idempotent
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hPbar : Pbar * Pbar = Pbar) (hQbar : Qbar * Qbar = Qbar)
    (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hPbarQbar : Pbar * Qbar = 0) (hQbarPbar : Qbar * Pbar = 0) :
    tensorBlockEdge P Q Pbar Qbar * tensorBlockEdge P Q Pbar Qbar =
      tensorBlockEdge P Q Pbar Qbar := by
  simp [tensorBlockEdge, add_mul, mul_add, ← TensorProduct.mapL_mul,
    hP, hQ, hPbar, hQbar, hPQ, hQP, hPbarQbar, hQbarPbar]

end QuantumTransportEndpoint
