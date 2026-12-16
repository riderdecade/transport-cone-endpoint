import TransportConeEndpoint.SourceCompletionSymmetric
import TransportConeEndpoint.SourceTensorEdge
/-! Symmetry of tensor products of symmetric bounded operators. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace
open scoped TensorProduct

theorem tensorMapL_symmetric
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F)
    (hP : ∀ x y : E, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hQ : ∀ x y : F, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ)
    (x y : E ⊗[ℂ] F) :
    ⟪TensorProduct.mapL P Q x, y⟫_ℂ =
      ⟪x, TensorProduct.mapL P Q y⟫_ℂ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [TensorProduct.inner_tmul, hP, hQ]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

theorem tensorBlockEdge_symmetric
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F)
    (hP : ∀ x y : E, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ)
    (hPbar : ∀ x y : F, ⟪Pbar x, y⟫_ℂ = ⟪x, Pbar y⟫_ℂ)
    (hQbar : ∀ x y : F, ⟪Qbar x, y⟫_ℂ = ⟪x, Qbar y⟫_ℂ)
    (x y : E ⊗[ℂ] F) :
    ⟪tensorBlockEdge P Q Pbar Qbar x, y⟫_ℂ =
      ⟪x, tensorBlockEdge P Q Pbar Qbar y⟫_ℂ := by
  simp only [tensorBlockEdge, add_apply, inner_add_left, inner_add_right,
    tensorMapL_symmetric P Qbar hP hQbar x y,
    tensorMapL_symmetric Q Pbar hQ hPbar x y]

theorem completedTensorBlockEdge_symmetric
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P Q : E →L[ℂ] E) (Pbar Qbar : F →L[ℂ] F)
    (hP : ∀ x y : E, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hQ : ∀ x y : E, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ)
    (hPbar : ∀ x y : F, ⟪Pbar x, y⟫_ℂ = ⟪x, Pbar y⟫_ℂ)
    (hQbar : ∀ x y : F, ⟪Qbar x, y⟫_ℂ = ⟪x, Qbar y⟫_ℂ)
    (x y : Completion (E ⊗[ℂ] F)) :
    ⟪completedTensorBlockEdge P Q Pbar Qbar x, y⟫_ℂ =
      ⟪x, completedTensorBlockEdge P Q Pbar Qbar y⟫_ℂ := by
  exact completion_symmetric (tensorBlockEdge P Q Pbar Qbar)
    (tensorBlockEdge_symmetric P Q Pbar Qbar hP hQ hPbar hQbar) x y

end QuantumTransportEndpoint
