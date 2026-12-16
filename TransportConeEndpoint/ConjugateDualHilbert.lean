import Mathlib.Analysis.InnerProductSpace.Dual

/-! The conjugate Hilbert space is represented canonically by the strong
complex dual, via the Fréchet--Riesz antiunitary. -/

namespace QuantumTransportEndpoint

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable instance strongDualInner : Inner ℂ (StrongDual ℂ H) where
  inner φ ψ := inner ℂ ((toDual ℂ H).symm ψ) ((toDual ℂ H).symm φ)

noncomputable instance strongDualInnerProductSpace :
    InnerProductSpace ℂ (StrongDual ℂ H) where
  norm_sq_eq_re_inner φ := by
    change ‖φ‖ ^ 2 = (inner ℂ ((toDual ℂ H).symm φ) ((toDual ℂ H).symm φ)).re
    rw [← (toDual ℂ H).symm.norm_map]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) ((toDual ℂ H).symm φ)).symm
  conj_inner_symm φ ψ := by
    change star (inner ℂ ((toDual ℂ H).symm φ) ((toDual ℂ H).symm ψ)) =
      inner ℂ ((toDual ℂ H).symm ψ) ((toDual ℂ H).symm φ)
    exact InnerProductSpace.conj_inner_symm _ _
  add_left φ ψ ξ := by
    change inner ℂ ((toDual ℂ H).symm ξ) ((toDual ℂ H).symm (φ + ψ)) =
      inner ℂ ((toDual ℂ H).symm ξ) ((toDual ℂ H).symm φ) +
      inner ℂ ((toDual ℂ H).symm ξ) ((toDual ℂ H).symm ψ)
    simp [map_add, inner_add_right]
  smul_left φ ψ c := by
    change inner ℂ ((toDual ℂ H).symm ψ) ((toDual ℂ H).symm (c • φ)) =
      star c * inner ℂ ((toDual ℂ H).symm ψ) ((toDual ℂ H).symm φ)
    rw [map_smulₛₗ]
    simp only [inner_smul_right, starRingEnd_apply]

end QuantumTransportEndpoint
