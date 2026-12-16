import TransportConeEndpoint.ConjugateDualHilbert
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The transpose on the conjugate Hilbert space represented as strong dual. -/

namespace QuantumTransportEndpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable def dualTranspose (T : H →L[ℂ] H) :
    StrongDual ℂ H →L[ℂ] StrongDual ℂ H :=
  (ContinuousLinearMap.compL ℂ H H ℂ).flip T

@[simp] theorem dualTranspose_apply (T : H →L[ℂ] H)
    (φ : StrongDual ℂ H) (x : H) :
    dualTranspose T φ x = φ (T x) := rfl

theorem dualTranspose_toDual (T : H →L[ℂ] H) (x : H) :
    dualTranspose T (InnerProductSpace.toDual ℂ H x) =
      InnerProductSpace.toDual ℂ H (T.adjoint x) := by
  ext y
  exact (T.adjoint_inner_left y x).symm

theorem dualTranspose_mul (T U : H →L[ℂ] H) :
    dualTranspose (T * U) = dualTranspose U * dualTranspose T := by
  ext φ x
  simp only [dualTranspose_apply, mul_apply_eq_comp, Function.comp_apply]

@[simp] theorem dualTranspose_zero :
    dualTranspose (0 : H →L[ℂ] H) = 0 := by
  ext φ x
  simp

end QuantumTransportEndpoint
