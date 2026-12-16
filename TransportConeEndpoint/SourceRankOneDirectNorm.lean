import TransportConeEndpoint.SourceRankOneExclusion
import TransportConeEndpoint.SourceDualSymmetric
/-! Direct source-model norm proof for the two-level endpoint witness. -/

namespace QuantumTransportEndpoint

open InnerProductSpace Module End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem sourceRankOneEdge_norm_eq_one
    (hInfinite : ¬ FiniteDimensional ℂ H) (u : H) (hu : ‖u‖ = 1) :
    ‖sourceRankOneEdge u‖ = 1 := by
  let T : sourceHilbert H →L[ℂ] sourceHilbert H := sourceRankOneEdge u
  have hIdem : T * T = T := sourceTensorEdge_rankOne_idempotent u hu
  let P : H →L[ℂ] H := rankOne ℂ u u
  let Q : H →L[ℂ] H := 1 - P
  have hPAdj : P.adjoint = P := by simp [P]
  have hQAdj : Q.adjoint = Q := by
    simp [Q, hPAdj, ContinuousLinearMap.adjoint_one]
  have hSym (x y : sourceHilbert H) :
      ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
    sourceTensorEdge_symmetric P Q hPAdj hQAdj x y
  have hApply (x : sourceHilbert H) : T (T x) = T x := by
    have h := congrArg (fun A : sourceHilbert H →L[ℂ] sourceHilbert H => A x) hIdem
    simpa only [mul_apply_eq_comp, Function.comp_apply] using h
  have hUpper : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1)
    intro x
    have hInner' : ‖T x‖ ^ 2 = RCLike.re ⟪x, T x⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (T x)]
      rw [hSym x (T x), hApply]
    have hInner : ‖T x‖ ^ 2 = (⟪x, T x⟫_ℂ).re := by
      simpa only [RCLike.re_eq_complex_re] using hInner'
    have hCS : (⟪x, T x⟫_ℂ).re ≤ ‖x‖ * ‖T x‖ :=
      (Complex.re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) x (T x))
    by_cases hZero : ‖T x‖ = 0
    · simp [hZero]
    · have hPosNorm : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
      nlinarith [norm_nonneg x]
  have hEigen : ¬ FiniteDimensional ℂ
      (eigenspace T.toLinearMap (1 : ℂ)) :=
    sourceTensorEdge_rankOne_infinite_one_eigenspace hInfinite u hu
  have hEigNonzero : eigenspace T.toLinearMap (1 : ℂ) ≠ ⊥ := by
    intro hBot
    apply hEigen
    rw [hBot]
    infer_instance
  obtain ⟨x, hx, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hEigNonzero
  have hTx : T x = x := by simpa using (mem_eigenspace_iff.mp hx)
  have hXPos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hRatio := T.ratio_le_opNorm x
  rw [hTx] at hRatio
  have hLower : (1 : ℝ) ≤ ‖T‖ := by
    simpa [div_self hXPos.ne'] using hRatio
  exact le_antisymm hUpper hLower

end QuantumTransportEndpoint
