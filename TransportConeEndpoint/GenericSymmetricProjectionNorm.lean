import TransportConeEndpoint.InfiniteProjectionGap
/-! Norm of a symmetric idempotent with a nonzero one-eigenspace. -/

namespace QuantumTransportEndpoint

open InnerProductSpace Module End

theorem norm_eq_one_of_symmetric_idempotent_infinite_one_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hIdem : T * T = T)
    (hSym : ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (hInfinite : ¬ FiniteDimensional ℂ
      (eigenspace T.toLinearMap (1 : ℂ))) :
    ‖T‖ = 1 := by
  have hApply (x : E) : T (T x) = T x := by
    have h := congrArg (fun A : E →L[ℂ] E => A x) hIdem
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
      (Complex.re_le_norm _).trans (norm_inner_le_norm x (T x))
    by_cases hZero : ‖T x‖ = 0
    · simp [hZero]
    · have hPosNorm : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
      nlinarith [norm_nonneg x]
  have hEigNonzero : eigenspace T.toLinearMap (1 : ℂ) ≠ ⊥ := by
    intro hBot
    apply hInfinite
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
