import TransportConeEndpoint.SourceEdgePositive
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Norm one for a nonzero orthogonal projection, stated on an abstract
Hilbert space to avoid unfolding the source tensor during elaboration. -/

namespace QuantumTransportEndpoint

open InnerProductSpace Module End

theorem exists_fixed_unit_of_infinite_one_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ
      (eigenspace T.toLinearMap (1 : ℂ))) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = x := by
  have hZeroRange : FiniteDimensional ℂ
      (0 : E →L[ℂ] E).toLinearMap.range := by
    change FiniteDimensional ℂ (LinearMap.range (0 : E →ₗ[ℂ] E))
    rw [LinearMap.range_zero]
    infer_instance
  obtain ⟨x, hx, hTx, _⟩ :=
    exists_nonzero_one_eigenvector_in_finite_rank_kernel T 0 hInfinite hZeroRange
  refine ⟨(‖x‖⁻¹ : ℂ) • x, norm_smul_inv_norm hx, ?_⟩
  simp [hTx]

theorem norm_eq_one_of_symmetric_idempotent_fixed_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (T : E →L[ℂ] E)
    (hIdem : T * T = T)
    (hSym : ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (x : E) (hx : ‖x‖ = 1) (hTx : T x = x) :
    ‖T‖ = 1 := by
  have hSelf : IsSelfAdjoint T :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSym
  have hStar : IsStarProjection T := ⟨hIdem, hSelf⟩
  have hUpper : ‖T‖ ≤ 1 := IsStarProjection.norm_le T hStar
  have hLower : (1 : ℝ) ≤ ‖T‖ := by
    have h := T.ratio_le_opNorm x
    simpa [hTx, hx] using h
  exact le_antisymm hUpper hLower

end QuantumTransportEndpoint
