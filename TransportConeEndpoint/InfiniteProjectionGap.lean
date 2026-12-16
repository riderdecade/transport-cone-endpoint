import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A functional-analytic obstruction used by the quantum endpoint counterexample.
This lemma does not yet construct the source transport cost or its tensor model. -/

namespace QuantumTransportEndpoint

open Module End

theorem compact_of_finite_dimensional_range
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (F : E →L[ℂ] E)
    (hFinite : FiniteDimensional ℂ F.toLinearMap.range) :
    IsCompactOperator F := by
  letI : FiniteDimensional ℂ F.toLinearMap.range := hFinite
  letI : LocallyCompactSpace F.toLinearMap.range :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℂ _
  have hRange (x : E) : F x ∈ F.toLinearMap.range := ⟨x, rfl⟩
  have hRestricted : IsCompactOperator
      (F.codRestrict F.toLinearMap.range hRange) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have hComposed : IsCompactOperator
      (F.toLinearMap.range.subtypeL ∘L
        F.codRestrict F.toLinearMap.range hRange) :=
    by
      change IsCompactOperator
        (F.toLinearMap.range.subtypeL ∘
          (F.codRestrict F.toLinearMap.range hRange))
      exact hRestricted.clm_comp _
  simpa only [ContinuousLinearMap.subtypeL_comp_codRestrict] using hComposed

theorem exists_nonzero_one_eigenvector_in_finite_rank_kernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T F : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (hFinite : FiniteDimensional ℂ F.toLinearMap.range) :
    ∃ x : E, x ≠ 0 ∧ T x = x ∧ F x = 0 := by
  classical
  let V := eigenspace T.toLinearMap (1 : ℂ)
  let W := F.toLinearMap.range
  letI : FiniteDimensional ℂ W := hFinite
  have hRange (v : V) : F v.val ∈ W := ⟨v.val, rfl⟩
  let f : V →ₗ[ℂ] W :=
    (F.toLinearMap.domRestrict V).codRestrict W hRange
  by_contra hNo
  have hNo' (x : E) (hTx : T x = x) (hFx : F x = 0) : x = 0 := by
    by_contra hx
    exact hNo ⟨x, hx, hTx, hFx⟩
  have hInjective : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply (f.ker).eq_bot_iff.mpr
    intro v hv
    apply Subtype.ext
    have hFv : F v.val = 0 := by
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    have hTv : T v.val = v.val := by
      simpa using mem_eigenspace_iff.mp v.property
    exact hNo' v.val hTv hFv
  exact hInfinite (FiniteDimensional.of_injective f hInjective)

theorem one_le_norm_sub_finite_rank_of_infinite_one_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T F : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (hFinite : FiniteDimensional ℂ F.toLinearMap.range) :
    (1 : ℝ) ≤ ‖T - F‖ := by
  obtain ⟨x, hx, hTx, hFx⟩ :=
    exists_nonzero_one_eigenvector_in_finite_rank_kernel T F hInfinite hFinite
  have hxnorm : ‖x‖ ≠ 0 := by simpa using hx
  have h := (T - F).ratio_le_opNorm x
  simpa [hTx, hFx, hxnorm] using h

theorem one_le_norm_sub_closure_finite_rank_family
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (S : Set (E →L[ℂ] E))
    (hFinite : ∀ F ∈ S, FiniteDimensional ℂ F.toLinearMap.range)
    (F : E →L[ℂ] E) (hF : F ∈ closure S) :
    (1 : ℝ) ≤ ‖T - F‖ := by
  have hClosed : IsClosed {G : E →L[ℂ] E | (1 : ℝ) ≤ ‖T - G‖} := by
    exact isClosed_le continuous_const (by fun_prop)
  have hSubset : S ⊆ {G : E →L[ℂ] E | (1 : ℝ) ≤ ‖T - G‖} := by
    intro G hG
    exact one_le_norm_sub_finite_rank_of_infinite_one_eigenspace
      T G hInfinite (hFinite G hG)
  exact closure_minimal hSubset hClosed hF

theorem infDist_closure_finite_rank_family_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (hNorm : ‖T‖ = 1)
    (S : Set (E →L[ℂ] E))
    (hFinite : ∀ F ∈ S, FiniteDimensional ℂ F.toLinearMap.range)
    (hZero : (0 : E →L[ℂ] E) ∈ S) :
    Metric.infDist T (closure S) = 1 := by
  have hZero' : (0 : E →L[ℂ] E) ∈ closure S := subset_closure hZero
  have hNonempty : (closure S).Nonempty := ⟨0, hZero'⟩
  apply le_antisymm
  · calc
      Metric.infDist T (closure S) ≤ dist T 0 := Metric.infDist_le_dist_of_mem hZero'
      _ = 1 := by simpa using hNorm
  · apply (Metric.le_infDist hNonempty).2
    intro F hF
    simpa only [dist_eq_norm] using
      one_le_norm_sub_closure_finite_rank_family T hInfinite S hFinite F hF

theorem not_mem_closure_compact_family_of_infinite_one_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (S : Set (E →L[ℂ] E))
    (hS : S ⊆ {F | IsCompactOperator F}) :
    T ∉ closure S := by
  intro hT
  have hT' : T ∈ closure {F : E →L[ℂ] E | IsCompactOperator F} :=
    closure_mono hS hT
  have hCompact : IsCompactOperator T := by
    simpa only [isClosed_setOfPred_isCompactOperator.closure_eq, Set.mem_ofPred_eq]
      using hT'
  exact hInfinite (ContinuousLinearMap.finite_dimensional_eigenspace
    hCompact (1 : ℂ) one_ne_zero)

theorem not_mem_closure_finite_rank_family_of_infinite_one_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)))
    (S : Set (E →L[ℂ] E))
    (hFinite : ∀ F ∈ S, FiniteDimensional ℂ F.toLinearMap.range) :
    T ∉ closure S := by
  apply not_mem_closure_compact_family_of_infinite_one_eigenspace T hInfinite S
  intro F hFS
  exact compact_of_finite_dimensional_range F (hFinite F hFS)

end QuantumTransportEndpoint
