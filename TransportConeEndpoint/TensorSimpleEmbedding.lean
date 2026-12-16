import TransportConeEndpoint.SourceTensorEdge
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Topology.Algebra.LinearMapCompletion

/-! A fixed left factor embeds the conjugate Hilbert space into the completed
tensor, giving the source edge an infinite one-eigenspace when its right block
has infinite range. -/

namespace QuantumTransportEndpoint

open scoped TensorProduct
open UniformSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def simpleTensorLeft (x : E) :
    F →L[ℂ] Completion (E ⊗[ℂ] F) :=
  Completion.toComplL.comp
    ((TensorProduct.mk ℂ E F x).mkContinuous ‖x‖
      (by
        intro y
        change ‖x ⊗ₜ[ℂ] y‖ ≤ ‖x‖ * ‖y‖
        simp))

@[simp] theorem simpleTensorLeft_apply (x : E) (y : F) :
    simpleTensorLeft x y = ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) :
      Completion (E ⊗[ℂ] F)) := rfl

@[simp] theorem norm_simpleTensorLeft (x : E) (y : F) :
    ‖simpleTensorLeft x y‖ = ‖x‖ * ‖y‖ := by
  simp

theorem simpleTensorLeft_injective {x : E} (hx : x ≠ 0) :
    Function.Injective (simpleTensorLeft (F := F) x) := by
  intro y z h
  have hzero : simpleTensorLeft x (y - z) = 0 := by
    rw [map_sub, sub_eq_zero.mpr h]
  have hnorm : ‖x‖ * ‖y - z‖ = 0 := by
    rw [← norm_simpleTensorLeft]
    simp [hzero]
  have hyz : ‖y - z‖ = 0 :=
    (mul_eq_zero.mp hnorm).resolve_left (by simpa using hx)
  exact sub_eq_zero.mp (norm_eq_zero.mp hyz)

end QuantumTransportEndpoint
