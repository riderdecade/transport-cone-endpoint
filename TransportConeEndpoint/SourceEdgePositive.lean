import TransportConeEndpoint.SourceDualSymmetric
import TransportConeEndpoint.SourceEndpointDefinitions
/-! Orthogonal projection blocks are positive in the literal source
completed-tensor model. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceTensorEdge_positive
    (P Q : H →L[ℂ] H)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hPAdj : P.adjoint = P) (hQAdj : Q.adjoint = Q) :
    sourcePositive (sourceTensorEdge P Q) := by
  let D : sourceHilbert H →L[ℂ] sourceHilbert H := sourceTensorEdge P Q
  have hIdem : D * D = D := sourceTensorEdge_idempotent P Q hP hQ hPQ hQP
  have hSym (x y : sourceHilbert H) :
      ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ :=
    sourceTensorEdge_symmetric P Q hPAdj hQAdj x y
  have hApply (x : sourceHilbert H) : D (D x) = D x := by
    have h := congrArg (fun T : sourceHilbert H →L[ℂ] sourceHilbert H => T x) hIdem
    simpa only [mul_apply_eq_comp, Function.comp_apply] using h
  constructor
  · exact hSym
  · intro x
    have hEq : ⟪D x, D x⟫_ℂ = ⟪x, D x⟫_ℂ := by
      simpa only [hApply] using hSym x (D x)
    rw [← hEq]
    exact inner_self_nonneg (x := D x) (𝕜 := ℂ)

end QuantumTransportEndpoint
