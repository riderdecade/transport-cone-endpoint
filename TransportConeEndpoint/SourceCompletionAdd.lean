import TransportConeEndpoint.SourceTwoLevelCost
/-! Addition commutes with extension from the algebraic Hilbert tensor
product to its completion. -/

namespace QuantumTransportEndpoint

open UniformSpace
open scoped TensorProduct

theorem sourceTensor_completion_add
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :
    A.completion + B.completion = (A + B).completion := by
  ext x
  apply Completion.ext' (A.completion + B.completion).continuous
    (A + B).completion.continuous
  intro y
  simp only [add_apply, ContinuousLinearMap.completion_apply_coe]
  exact (Completion.coe_add (A y) (B y)).symm

theorem sourceTensor_completion_smul
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : ℂ) (A : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :
    (c • A).completion = c • A.completion := by
  ext x
  apply Completion.ext' (c • A).completion.continuous
    (c • A.completion).continuous
  intro y
  simp only [ContinuousLinearMap.completion_apply_coe, smul_apply]
  exact Completion.coe_smul c (A y)

theorem sourceTensor_completion_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    (0 : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)).completion = 0 := by
  ext x
  apply Completion.ext' (0 : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)).completion.continuous
    (0 : Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F)).continuous
  intro y
  simp

theorem sourceTensor_completion_sum
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Finset ι) (A : ι → (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :
    (∑ i ∈ s, A i).completion = ∑ i ∈ s, (A i).completion := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (sourceTensor_completion_zero (E := E) (F := F))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ← sourceTensor_completion_add, ih]

theorem sourceTensor_two_level_sum
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B C D : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)) :
    (0 : ℂ) • A + (1 : ℂ) • B + ((1 : ℂ) • C + (0 : ℂ) • D) = B + C := by
  ext x
  simp only [add_apply, smul_apply]
  have hA : (0 : ℂ) • A x = 0 := zero_smul ℂ (A x)
  have hB : (1 : ℂ) • B x = B x := one_smul ℂ (B x)
  have hC : (1 : ℂ) • C x = C x := one_smul ℂ (C x)
  have hD : (0 : ℂ) • D x = 0 := zero_smul ℂ (D x)
  rw [hA, hB, hC, hD]
  simp

theorem sourceTensor_completion_congr
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A B : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)}
    (h : A = B) : A.completion = B.completion := congrArg _ h

end QuantumTransportEndpoint
