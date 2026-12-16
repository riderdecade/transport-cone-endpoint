import TransportConeEndpoint.SourceEndpointDefinitions
/-! Algebraic closure of the literal source positivity predicate. -/

namespace QuantumTransportEndpoint

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourcePositive_zero :
    sourcePositive (0 : sourceHilbert H →L[ℂ] sourceHilbert H) := by
  constructor
  · intro x y
    change ⟪(0 : sourceHilbert H), y⟫_ℂ = ⟪x, 0⟫_ℂ
    calc
      ⟪(0 : sourceHilbert H), y⟫_ℂ = 0 := inner_zero_left (𝕜 := ℂ) y
      _ = ⟪x, 0⟫_ℂ := (inner_zero_right (𝕜 := ℂ) x).symm
  · intro x
    change 0 ≤ (⟪x, (0 : sourceHilbert H)⟫_ℂ).re
    have h : ⟪x, (0 : sourceHilbert H)⟫_ℂ = 0 :=
      inner_zero_right (𝕜 := ℂ) x
    rw [h]
    exact le_refl 0

theorem sourcePositive_add
    {C D : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : sourcePositive C) (hD : sourcePositive D) :
    sourcePositive (C + D) := by
  constructor
  · intro x y
    change ⟪C x + D x, y⟫_ℂ = ⟪x, C y + D y⟫_ℂ
    calc
      ⟪C x + D x, y⟫_ℂ = ⟪C x, y⟫_ℂ + ⟪D x, y⟫_ℂ :=
        inner_add_left (𝕜 := ℂ) (C x) (D x) y
      _ = ⟪x, C y⟫_ℂ + ⟪x, D y⟫_ℂ :=
        congrArg₂ (· + ·) (hC.1 x y) (hD.1 x y)
      _ = ⟪x, C y + D y⟫_ℂ :=
        (inner_add_right (𝕜 := ℂ) x (C y) (D y)).symm
  · intro x
    change 0 ≤ (⟪x, C x + D x⟫_ℂ).re
    calc
      0 ≤ (⟪x, C x⟫_ℂ).re + (⟪x, D x⟫_ℂ).re :=
        add_nonneg (hC.2 x) (hD.2 x)
      _ = (⟪x, C x + D x⟫_ℂ).re := by
        rw [← Complex.add_re]
        exact congrArg Complex.re
          (inner_add_right (𝕜 := ℂ) x (C x) (D x)).symm

theorem sourcePositive_nonneg_smul
    (r : ℝ) (hr : 0 ≤ r)
    {C : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : sourcePositive C) :
    sourcePositive ((r : ℂ) • C) := by
  constructor
  · intro x y
    change ⟪(r : ℂ) • C x, y⟫_ℂ = ⟪x, (r : ℂ) • C y⟫_ℂ
    calc
      ⟪(r : ℂ) • C x, y⟫_ℂ = star (r : ℂ) * ⟪C x, y⟫_ℂ :=
        inner_smul_left (𝕜 := ℂ) (C x) y (r : ℂ)
      _ = (r : ℂ) * ⟪x, C y⟫_ℂ := by
        simp [hC.1 x y]
      _ = ⟪x, (r : ℂ) • C y⟫_ℂ :=
        (inner_smul_right (𝕜 := ℂ) x (C y) (r : ℂ)).symm
  · intro x
    change 0 ≤ (⟪x, (r : ℂ) • C x⟫_ℂ).re
    have hInner : ⟪x, (r : ℂ) • C x⟫_ℂ =
        (r : ℂ) * ⟪x, C x⟫_ℂ :=
      inner_smul_right (𝕜 := ℂ) x (C x) (r : ℂ)
    calc
      0 ≤ r * (⟪x, C x⟫_ℂ).re := mul_nonneg hr (hC.2 x)
      _ = (⟪x, (r : ℂ) • C x⟫_ℂ).re := by
        rw [hInner, Complex.mul_re]
        simp

end QuantumTransportEndpoint
