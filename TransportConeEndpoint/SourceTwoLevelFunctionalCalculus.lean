import TransportConeEndpoint.SourceTwoLevelIdentity
import TransportConeEndpoint.SourceEdgePositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-! The literal completed-tensor difference operator and its functional-calculus
cost. The spectral-block cost is defined separately in `SourceEndpointDefinitions`.
-/

namespace QuantumTransportEndpoint

noncomputable section

open InnerProductSpace UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The original difference `P ⊗ I - I ⊗ Pᵀ`, on the source completed tensor. -/
def sourceTwoLevelDifference (P : H →L[ℂ] H) :
    sourceHilbert H →L[ℂ] sourceHilbert H :=
  (TensorProduct.mapL P 1 - TensorProduct.mapL 1 (dualTranspose P)).completion

/-- The original continuous-functional-calculus cost `|Δ|^q`. -/
def sourceTwoLevelFunctionalCost (q : ℝ) (P : H →L[ℂ] H) :
    sourceHilbert H →L[ℂ] sourceHilbert H := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  letI : CStarAlgebra (sourceHilbert H →L[ℂ] sourceHilbert H) := inferInstance
  letI : ContinuousFunctionalCalculus ℂ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  exact CFC.rpow (CFC.abs (sourceTwoLevelDifference P)) q

/-- Self-adjointness using the completed source tensor's inner product. -/
def sourceIsSelfAdjoint (D : sourceHilbert H →L[ℂ] sourceHilbert H) : Prop := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  exact star D = D

theorem sourceTwoLevelDifference_apply_simple (P : H →L[ℂ] H)
    (x : H) (φ : StrongDual ℂ H) :
    sourceTwoLevelDifference P
      ((x ⊗ₜ[ℂ] φ : H ⊗[ℂ] StrongDual ℂ H) : sourceHilbert H) =
      (((P x ⊗ₜ[ℂ] φ) - (x ⊗ₜ[ℂ] dualTranspose P φ) :
        H ⊗[ℂ] StrongDual ℂ H) : sourceHilbert H) := by
  simp [sourceTwoLevelDifference, TensorProduct.mapL_tmul]

private theorem sourceTensor_completion_mul
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :
    A.completion * B.completion = (A * B).completion := by
  ext x
  apply Completion.ext' (A.completion.continuous.comp B.completion.continuous)
    (A * B).completion.continuous
  intro y
  simp only [mul_apply_eq_comp, Function.comp_apply,
    ContinuousLinearMap.completion_apply_coe]

private theorem sourceTwoLevelDifference_sq_algebraic
    (P : H →L[ℂ] H) (hP : P * P = P) :
    (TensorProduct.mapL P 1 - TensorProduct.mapL 1 (dualTranspose P)) *
        (TensorProduct.mapL P 1 - TensorProduct.mapL 1 (dualTranspose P)) =
      tensorBlockEdge P (1 - P) (dualTranspose P) (dualTranspose (1 - P)) := by
  have hPt : dualTranspose P * dualTranspose P = dualTranspose P := by
    rw [← dualTranspose_mul, hP]
  apply ContinuousLinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x φ =>
      simp [tensorBlockEdge, TensorProduct.mapL_tmul, dualTranspose_one_sub,
        mul_apply_eq_comp, hP, hPt]
      have hPx : P (P x) = P x := by
        simpa only [mul_apply_eq_comp, Function.comp_apply] using
          congrArg (fun T : H →L[ℂ] H => T x) hP
      have hPtφ : dualTranspose P (dualTranspose P φ) = dualTranspose P φ := by
        simpa only [mul_apply_eq_comp, Function.comp_apply] using
          congrArg (fun T : StrongDual ℂ H →L[ℂ] StrongDual ℂ H => T φ) hPt
      rw [hPx, hPtφ]
      simp only [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
      abel
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem sourceTwoLevelDifference_sq_edge
    (P : H →L[ℂ] H) (hP : P * P = P) :
    sourceTwoLevelDifference P * sourceTwoLevelDifference P =
      sourceTensorEdge P (1 - P) := by
  unfold sourceTwoLevelDifference sourceTensorEdge completedTensorBlockEdge
  rw [sourceTensor_completion_mul]
  exact congrArg ContinuousLinearMap.completion
    (sourceTwoLevelDifference_sq_algebraic P hP)

theorem sourceTwoLevelDifference_selfadjoint
    (P : H →L[ℂ] H) (hAdj : P.adjoint = P) :
    sourceIsSelfAdjoint (sourceTwoLevelDifference P) := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  change IsSelfAdjoint (sourceTwoLevelDifference P)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  unfold sourceTwoLevelDifference
  apply completion_symmetric
  intro a b
  have hPs (u v : H) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := by
    simpa [hAdj] using (P.adjoint_inner_left v u)
  have hId (u v : H) : ⟪(1 : H →L[ℂ] H) u, v⟫_ℂ =
      ⟪u, (1 : H →L[ℂ] H) v⟫_ℂ := by simp
  have hDual (u v : StrongDual ℂ H) :
      ⟪dualTranspose P u, v⟫_ℂ = ⟪u, dualTranspose P v⟫_ℂ :=
    dualTranspose_symmetric P hAdj u v
  have hDualId (u v : StrongDual ℂ H) :
      ⟪(1 : StrongDual ℂ H →L[ℂ] StrongDual ℂ H) u, v⟫_ℂ =
      ⟪u, (1 : StrongDual ℂ H →L[ℂ] StrongDual ℂ H) v⟫_ℂ := by simp
  simpa only [sub_apply, inner_sub_left, inner_sub_right] using
    congrArg₂ (· - ·)
      (tensorMapL_symmetric P 1 hPs hDualId a b)
      (tensorMapL_symmetric 1 (dualTranspose P) hId hDual a b)

theorem sourceTensorEdge_selfadjoint
    (P Q : H →L[ℂ] H) (hP : P.adjoint = P) (hQ : Q.adjoint = Q) :
    sourceIsSelfAdjoint (sourceTensorEdge P Q) := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  change IsSelfAdjoint (sourceTensorEdge P Q)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  exact sourceTensorEdge_symmetric P Q hP hQ x y

/-- The real CFC power on bounded operators over the completed source tensor. -/
def sourceCfcPower (q : ℝ) (D : sourceHilbert H →L[ℂ] sourceHilbert H) :
    sourceHilbert H →L[ℂ] sourceHilbert H := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  letI : CStarAlgebra (sourceHilbert H →L[ℂ] sourceHilbert H) := inferInstance
  letI : ContinuousFunctionalCalculus ℂ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  exact CFC.rpow D q

theorem sourceCfcPower_projection (D : sourceHilbert H →L[ℂ] sourceHilbert H)
    (hSA : sourceIsSelfAdjoint D) (hSq : D * D = D) (q : ℝ) (hq : 0 < q) :
    sourceCfcPower q D = D := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  letI : CStarAlgebra (sourceHilbert H →L[ℂ] sourceHilbert H) := inferInstance
  letI : ContinuousFunctionalCalculus ℂ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hStar : star D = D := hSA
  have hSA' : IsSelfAdjoint D := hStar
  have hNonneg : 0 ≤ D := by
    have h := star_mul_self_nonneg D
    rwa [hStar, hSq] at h
  have hSpec : spectrum ℝ D ⊆ {0, 1} :=
    (isIdempotentElem_iff_spectrum_subset ℝ D hSA').mp hSq
  change D ^ q = D
  rw [CFC.rpow_eq_cfc_real (a := D) (y := q) hNonneg]
  calc
    cfc (fun x : ℝ => x ^ q) D = cfc (fun x : ℝ => x) D := by
      apply cfc_congr
      intro x hx
      have hx' := hSpec hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · simp [Real.zero_rpow hq.ne']
      · simp
    _ = D := cfc_id' ℝ D hSA'

/-- On a two-level observable, the literal functional-calculus cost agrees
with the two cross spectral blocks, for every positive real exponent. -/
theorem sourceTwoLevelFunctionalCost_eq_edge
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) (q : ℝ) (hq : 0 < q) :
    sourceTwoLevelFunctionalCost q P = sourceTensorEdge P (1 - P) := by
  let Q : H →L[ℂ] H := 1 - P
  let D : sourceHilbert H →L[ℂ] sourceHilbert H := sourceTensorEdge P Q
  let Δ : sourceHilbert H →L[ℂ] sourceHilbert H := sourceTwoLevelDifference P
  have hQ : Q * Q = Q := by dsimp [Q]; simp [mul_sub, sub_mul, hP]
  have hPQ : P * Q = 0 := by dsimp [Q]; simp [mul_sub, hP]
  have hQP : Q * P = 0 := by dsimp [Q]; simp [sub_mul, hP]
  have hQAdj : Q.adjoint = Q := by
    dsimp [Q]
    simp [hAdj, ContinuousLinearMap.adjoint_one]
  have hDsq : D * D = D := sourceTensorEdge_idempotent P Q hP hQ hPQ hQP
  have hΔsq : Δ * Δ = D := sourceTwoLevelDifference_sq_edge P hP
  have hDsa : sourceIsSelfAdjoint D := sourceTensorEdge_selfadjoint P Q hAdj hQAdj
  have hΔsa : sourceIsSelfAdjoint Δ := sourceTwoLevelDifference_selfadjoint P hAdj
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  letI : CStarAlgebra (sourceHilbert H →L[ℂ] sourceHilbert H) := inferInstance
  letI : ContinuousFunctionalCalculus ℂ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ
      (sourceHilbert H →L[ℂ] sourceHilbert H) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hDstar : star D = D := hDsa
  have hΔstar : star Δ = Δ := hΔsa
  have hDnonneg : 0 ≤ D := by
    have h := star_mul_self_nonneg D
    rwa [hDstar, hDsq] at h
  have hAbs : CFC.abs Δ = D := by
    rw [CFC.abs, hΔstar, hΔsq]
    exact (CFC.sqrt_eq_iff D D hDnonneg hDnonneg).mpr hDsq
  have hPow : sourceCfcPower q D = D :=
    sourceCfcPower_projection D hDsa hDsq q hq
  change CFC.rpow D q = D at hPow
  change CFC.rpow (CFC.abs Δ) q = D
  rw [hAbs]
  exact hPow

theorem sourceTwoLevelFunctionalCost_eq_sourceG
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) (q : ℝ) (hq : 0 < q) :
    sourceTwoLevelFunctionalCost q P = sourceG q (twoLevelData P hP hAdj) := by
  rw [sourceTwoLevelFunctionalCost_eq_edge P hP hAdj q hq,
    sourceG_twoLevel_eq_edge P hP hAdj q hq]

end

end QuantumTransportEndpoint
