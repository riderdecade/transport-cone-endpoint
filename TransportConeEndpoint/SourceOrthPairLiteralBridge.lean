import TransportConeEndpoint.SourceOrthPairCone
import TransportConeEndpoint.SourceCompletionAdd
/-! Identification of the source's projection-block pair cost with the
rank-one tensor-vector presentation used for the finite cone. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private theorem sourceTensor_coe_smul (c : ℂ)
    (t : H ⊗[ℂ] StrongDual ℂ H) :
    ((c • t : H ⊗[ℂ] StrongDual ℂ H) : sourceHilbert H) =
      c • (t : sourceHilbert H) := by
  let I : (H ⊗[ℂ] StrongDual ℂ H) →L[ℂ]
    (H ⊗[ℂ] StrongDual ℂ H) := 1
  have h := congrArg
    (fun T : sourceHilbert H →L[ℂ] sourceHilbert H => T (t : sourceHilbert H))
    (sourceTensor_completion_smul c I)
  simp only [ContinuousLinearMap.completion_apply_coe, smul_apply] at h
  change ((c • t : H ⊗[ℂ] StrongDual ℂ H) : sourceHilbert H) =
    c • (t : sourceHilbert H) at h
  exact h

private theorem sourceTensorRankOne_apply_simple (u v x y : H) :
    rankOne ℂ (sourceTensorVector u v) (sourceTensorVector u v)
      (sourceTensorVector x y) =
      ((rankOne ℂ u u x ⊗ₜ[ℂ]
        dualTranspose (rankOne ℂ v v) (toDual ℂ H y) :
          H ⊗[ℂ] StrongDual ℂ H) : sourceHilbert H) := by
  letI : Inner ℂ (StrongDual ℂ H) := strongDualInner
  letI : InnerProductSpace ℂ (StrongDual ℂ H) := strongDualInnerProductSpace
  have hDual : ⟪toDual ℂ H v, toDual ℂ H y⟫_ℂ = ⟪y, v⟫_ℂ := by
    change ⟪(toDual ℂ H).symm (toDual ℂ H y),
      (toDual ℂ H).symm (toDual ℂ H v)⟫_ℂ = _
    simp
  rw [rankOne_apply, dualTranspose_rankOne_self]
  simp only [sourceTensorVector]
  simp only [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
  simp only [rankOne_apply]
  simp only [toDual_apply_apply, hDual]
  rw [TensorProduct.smul_tmul_smul, sourceTensor_coe_smul]

theorem sourceOrthPairCost_eq_sourceTensorEdge_rankOne (u v : H) :
    sourceOrthPairCost u v =
      sourceTensorEdge (rankOne ℂ u u) (rankOne ℂ v v) := by
  ext z
  apply Completion.ext'
    (sourceOrthPairCost u v).continuous
    (sourceTensorEdge (rankOne ℂ u u) (rankOne ℂ v v)).continuous
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x φ =>
    obtain ⟨y, rfl⟩ := (toDual ℂ H).surjective φ
    simp only [sourceOrthPairCost, add_apply, sourceTensorEdge_apply_simple]
    rw [show (((x ⊗ₜ[ℂ] toDual ℂ H y : H ⊗[ℂ] StrongDual ℂ H) :
      sourceHilbert H)) = sourceTensorVector x y from rfl]
    rw [sourceTensorRankOne_apply_simple u v x y,
      sourceTensorRankOne_apply_simple v u x y]
    simp only [dualTranspose_toDual, Completion.coe_add]
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb

def sourceOrthPairConeLiteral :
    Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {F | ∃ (s : Finset (H × H)) (c : H × H → ℝ),
    (∀ p ∈ s, 0 ≤ c p ∧ isOrthogonalUnitPair p.1 p.2) ∧
    F = ∑ p ∈ s, (c p : ℂ) •
      sourceTensorEdge (rankOne ℂ p.1 p.1) (rankOne ℂ p.2 p.2)}

theorem sourceOrthPairCone_eq_literal :
    sourceOrthPairCone (H := H) = sourceOrthPairConeLiteral (H := H) := by
  ext F
  constructor
  · rintro ⟨s, c, hc, hF⟩
    exact ⟨s, c, hc, by simpa only [← sourceOrthPairCost_eq_sourceTensorEdge_rankOne] using hF⟩
  · rintro ⟨s, c, hc, hF⟩
    exact ⟨s, c, hc, by simpa only [sourceOrthPairCost_eq_sourceTensorEdge_rankOne] using hF⟩

end QuantumTransportEndpoint
