import TransportConeEndpoint.SourceOrthPairCone
/-! Finite rank of every finite conic sum of orthogonal-pair costs. -/

namespace QuantumTransportEndpoint

open InnerProductSpace Module End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem finite_range_of_mem_sourceOrthPairCone
    {F : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hF : F ∈ sourceOrthPairCone (H := H)) :
    FiniteDimensional ℂ F.toLinearMap.range := by
  classical
  obtain ⟨s, c, _, rfl⟩ := hF
  let E := sourceHilbert H
  let W : Submodule ℂ E :=
    Submodule.span ℂ
      ((s.image (fun p : H × H => sourceTensorVector p.1 p.2) ∪
        s.image (fun p : H × H => sourceTensorVector p.2 p.1) : Finset E) : Set E)
  have hle :
      (∑ p ∈ s, (c p : ℂ) • sourceOrthPairCost p.1 p.2).toLinearMap.range ≤ W := by
    rintro w ⟨x, rfl⟩
    change (∑ p ∈ s, (c p : ℂ) • sourceOrthPairCost p.1 p.2) x ∈ W
    simp only [sum_apply, smul_apply]
    apply Submodule.sum_mem
    intro p hp
    apply Submodule.smul_mem
    simp only [sourceOrthPairCost, ContinuousLinearMap.add_apply, rankOne_apply]
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hp))
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hp))
  exact Submodule.finiteDimensional_of_le hle

end QuantumTransportEndpoint
