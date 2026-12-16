import TransportConeEndpoint.SourceOrthPairCone
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Literal finite-spectrum and endpoint-tail definitions on the source tensor.
The remaining bridge must identify these spectral blocks with the functional
calculus cost of each self-adjoint finite-spectrum observable. -/

namespace QuantumTransportEndpoint

open UniformSpace InnerProductSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A finite orthogonal spectral decomposition of a self-adjoint observable. -/
structure FiniteSpectralData (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  n : ℕ
  eigenvalue : Fin n → ℝ
  projection : Fin n → H →L[ℂ] H
  idempotent : ∀ i, projection i * projection i = projection i
  selfAdjoint : ∀ i, (projection i).adjoint = projection i
  orthogonal : ∀ i j, i ≠ j → projection i * projection j = 0
  complete : (∑ i : Fin n, projection i) = 1

noncomputable def sourceSpectralBlock (P Q : H →L[ℂ] H) :
    sourceHilbert H →L[ℂ] sourceHilbert H :=
  (TensorProduct.mapL P (dualTranspose Q)).completion

/-- The finite-order cost given by the spectral block formula. -/
noncomputable def sourceG (q : ℝ) (A : FiniteSpectralData H) :
    sourceHilbert H →L[ℂ] sourceHilbert H :=
  ∑ i : Fin A.n, ∑ j : Fin A.n,
    (((|A.eigenvalue i - A.eigenvalue j| ^ q : ℝ) : ℂ) •
      sourceSpectralBlock (A.projection i) (A.projection j))

/-- Finite conic sums of order-`q` finite-spectrum costs. -/
def sourceFiniteOrderCone (q : ℝ) :
    Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {C | ∃ n : ℕ, ∃ A : Fin n → FiniteSpectralData H,
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧
      C = ∑ i : Fin n, (c i : ℂ) • sourceG q (A i)}

/-- Positivity of a bounded operator, stated in the completed tensor inner product. -/
def sourcePositive (C : sourceHilbert H →L[ℂ] sourceHilbert H) : Prop :=
  (∀ x y : sourceHilbert H, ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ) ∧
    ∀ x : sourceHilbert H, 0 ≤ (⟪x, C x⟫_ℂ).re

/-- The source's positive operator and literal eventual all-exponents tail condition. -/
def sourceEndpoint : Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {C | sourcePositive C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      ∃ B ∈ sourceFiniteOrderCone (H := H) q, ‖C - B‖ < ε}

end QuantumTransportEndpoint
