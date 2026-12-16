import TransportConeEndpoint.InfiniteProjectionGap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Finite-rank closure obstruction for cones built from rank-one tensor costs.
The identification with the source's completed tensor product is a later step. -/

namespace QuantumTransportEndpoint

open Module End InnerProductSpace

theorem finite_range_rankOne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) :
    FiniteDimensional ℂ (rankOne ℂ u v).toLinearMap.range := by
  have hle : (rankOne ℂ u v).toLinearMap.range ≤
      Submodule.span ℂ ({u} : Set E) := by
    rintro w ⟨x, rfl⟩
    change inner ℂ v x • u ∈ Submodule.span ℂ ({u} : Set E)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  exact Submodule.finiteDimensional_of_le hle

theorem finite_range_rankOne_sum
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (u v : ι → E) (c : ι → ℂ) :
    FiniteDimensional ℂ
      (∑ i ∈ s, c i • rankOne ℂ (u i) (v i)).toLinearMap.range := by
  classical
  let W : Submodule ℂ E := Submodule.span ℂ ((s.image u : Finset E) : Set E)
  have hle : (∑ i ∈ s, c i • rankOne ℂ (u i) (v i)).toLinearMap.range ≤ W := by
    rintro w ⟨x, rfl⟩
    change (∑ i ∈ s, c i • rankOne ℂ (u i) (v i)) x ∈ W
    simp only [sum_apply, smul_apply]
    apply Submodule.sum_mem
    intro i hi
    rw [rankOne_apply]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u hi))
  exact Submodule.finiteDimensional_of_le hle

def finiteRankOneSums
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Set (E →L[ℂ] E) :=
  {F | ∃ (s : Finset ℕ) (u v : ℕ → E) (c : ℕ → ℂ),
    F = ∑ i ∈ s, c i • rankOne ℂ (u i) (v i)}

theorem finite_range_of_mem_finiteRankOneSums
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : E →L[ℂ] E} (hF : F ∈ finiteRankOneSums E) :
    FiniteDimensional ℂ F.toLinearMap.range := by
  obtain ⟨s, u, v, c, rfl⟩ := hF
  exact finite_range_rankOne_sum s u v c

theorem zero_mem_finiteRankOneSums
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (0 : E →L[ℂ] E) ∈ finiteRankOneSums E := by
  refine ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  simp

theorem infDist_closure_finiteRankOneSums_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (hNorm : ‖T‖ = 1) :
    Metric.infDist T (closure (finiteRankOneSums E)) = 1 := by
  exact infDist_closure_finite_rank_family_eq_one T hInfinite hNorm
    (finiteRankOneSums E)
    (fun _ hF => finite_range_of_mem_finiteRankOneSums hF)
    zero_mem_finiteRankOneSums

theorem infDist_infinite_projection_from_finiteRankOneSums_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (hInfinite : ¬ FiniteDimensional ℂ K) :
    Metric.infDist K.starProjection
      (closure (finiteRankOneSums E)) = 1 := by
  have hNonzero : K ≠ ⊥ := by
    intro hK
    rw [hK] at hInfinite
    exact hInfinite inferInstance
  have hEigenspace :
      ¬ FiniteDimensional ℂ
        (eigenspace K.starProjection.toLinearMap (1 : ℂ)) := by
    intro hFinite
    let _ := hFinite
    apply hInfinite
    have hle : K ≤ eigenspace K.starProjection.toLinearMap (1 : ℂ) := by
      intro x hx
      apply mem_eigenspace_iff.mpr
      simpa using K.starProjection_mem_subspace_eq_self ⟨x, hx⟩
    exact Submodule.finiteDimensional_of_le hle
  exact infDist_closure_finiteRankOneSums_eq_one
    K.starProjection hEigenspace (K.norm_starProjection hNonzero)

end QuantumTransportEndpoint
