import TransportConeEndpoint.TensorBlockProjection
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-! Extend the algebraic two-block edge to the completed Hilbert tensor. -/

namespace QuantumTransportEndpoint

open scoped TensorProduct
open UniformSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def completedTensorBlockEdge
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F) :
    Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) :=
  (tensorBlockEdge P Q Pbar Qbar).completion

theorem completedTensorBlockEdge_apply_simple
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F)
    (x : E) (y : F) :
    completedTensorBlockEdge P Q Pbar Qbar
      ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) =
      ((P x ⊗ₜ[ℂ] Qbar y + Q x ⊗ₜ[ℂ] Pbar y : E ⊗[ℂ] F) :
        Completion (E ⊗[ℂ] F)) := by
  simp [completedTensorBlockEdge, tensorBlockEdge, TensorProduct.mapL_tmul]

theorem completedTensorBlockEdge_fixed_simple
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F)
    (x : E) (y : F)
    (hPx : P x = x) (hQx : Q x = 0)
    (hQbarY : Qbar y = y) (hPbarY : Pbar y = 0) :
    completedTensorBlockEdge P Q Pbar Qbar
      ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) =
      ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) := by
  rw [completedTensorBlockEdge_apply_simple]
  simp [hPx, hQx, hQbarY, hPbarY]

theorem completedTensorBlockEdge_idempotent
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hPbar : Pbar * Pbar = Pbar) (hQbar : Qbar * Qbar = Qbar)
    (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hPbarQbar : Pbar * Qbar = 0) (hQbarPbar : Qbar * Pbar = 0) :
    completedTensorBlockEdge P Q Pbar Qbar *
      completedTensorBlockEdge P Q Pbar Qbar =
        completedTensorBlockEdge P Q Pbar Qbar := by
  let D := tensorBlockEdge P Q Pbar Qbar
  have hD : D * D = D := tensorBlockEdge_idempotent P Q Pbar Qbar
    hP hQ hPbar hQbar hPQ hQP hPbarQbar hQbarPbar
  change D.completion * D.completion = D.completion
  ext x
  apply Completion.ext' (D.completion.continuous.comp D.completion.continuous)
    D.completion.continuous
  intro y
  simp only [Function.comp_apply, ContinuousLinearMap.completion_apply_coe]
  have hDy : D (D y) = D y := by
    simpa only [mul_apply_eq_comp, Function.comp_apply] using
      congrArg (fun f : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F) => f y) hD
  exact congrArg (fun z : E ⊗[ℂ] F => (z : Completion (E ⊗[ℂ] F))) hDy

end QuantumTransportEndpoint
