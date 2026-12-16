import TransportConeEndpoint.TensorSimpleEmbedding
import TransportConeEndpoint.InfiniteProjectionGap
/-! The one-eigenspace obstruction in the literal completed source tensor. -/

namespace QuantumTransportEndpoint

open scoped TensorProduct
open UniformSpace
open Module End

set_option maxHeartbeats 400000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceTensorEdge_fixed_dual (P Q : H →L[ℂ] H)
    (x : H) (φ : StrongDual ℂ H)
    (hPx : P x = x) (hQx : Q x = 0)
    (hQφ : dualTranspose Q φ = φ) (hPφ : dualTranspose P φ = 0) :
    sourceTensorEdge P Q
      ((x ⊗ₜ[ℂ] φ : H ⊗[ℂ] StrongDual ℂ H) :
        Completion (H ⊗[ℂ] StrongDual ℂ H)) =
      ((x ⊗ₜ[ℂ] φ : H ⊗[ℂ] StrongDual ℂ H) :
        Completion (H ⊗[ℂ] StrongDual ℂ H)) := by
  rw [sourceTensorEdge, completedTensorBlockEdge_apply_simple]
  simp [hPx, hQx, hQφ, hPφ]

theorem sourceTensorEdge_infinite_one_eigenspace
    (P Q : H →L[ℂ] H) (x : H)
    (hx : x ≠ 0) (hPx : P x = x) (hQx : Q x = 0)
    (hInfinite : ¬ FiniteDimensional ℂ
      (↥(eigenspace (dualTranspose Q).toLinearMap (1 : ℂ) ⊓
        LinearMap.ker (dualTranspose P).toLinearMap))) :
    ¬ FiniteDimensional ℂ
      (eigenspace (sourceTensorEdge P Q).toLinearMap (1 : ℂ)) := by
  classical
  let V : Submodule ℂ (StrongDual ℂ H) :=
    eigenspace (dualTranspose Q).toLinearMap (1 : ℂ) ⊓
    LinearMap.ker (dualTranspose P).toLinearMap
  let W : Submodule ℂ (Completion (H ⊗[ℂ] StrongDual ℂ H)) :=
    eigenspace (sourceTensorEdge P Q).toLinearMap (1 : ℂ)
  have hMap (φ : V) : simpleTensorLeft x φ.val ∈ W := by
    have hQφ : dualTranspose Q φ.val = φ.val := by
      simpa using (mem_eigenspace_iff.mp φ.property.1)
    have hPφ : dualTranspose P φ.val = 0 :=
      LinearMap.mem_ker.mp φ.property.2
    apply mem_eigenspace_iff.mpr
    simpa [simpleTensorLeft_apply] using
      sourceTensorEdge_fixed_dual P Q x φ.val hPx hQx hQφ hPφ
  let f : V →ₗ[ℂ] W :=
    ((simpleTensorLeft x).toLinearMap.domRestrict V).codRestrict W hMap
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply simpleTensorLeft_injective (F := StrongDual ℂ H) hx
    exact congrArg Subtype.val hab
  intro hFinite
  letI : FiniteDimensional ℂ W := hFinite
  exact hInfinite (FiniteDimensional.of_injective f hf)

end QuantumTransportEndpoint
