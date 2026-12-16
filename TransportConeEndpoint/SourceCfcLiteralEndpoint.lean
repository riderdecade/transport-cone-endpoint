import TransportConeEndpoint.SourceTwoLevelFunctionalCalculus
import TransportConeEndpoint.SourceLiteralEndpoint
/-! The original functional-calculus costs in the unweighted finite-sum
endpoint. The observable class is stated directly by self-adjointness and
finite spectrum, without assuming a spectral-decomposition equivalence. -/

namespace QuantumTransportEndpoint

noncomputable section

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Positivity in the literal Loewner order on bounded source-tensor operators. -/
def sourceOperatorNonnegative
    (C : sourceHilbert H →L[ℂ] sourceHilbert H) : Prop := by
  letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
  exact 0 ≤ C

/-- A bounded self-adjoint observable with finite complex spectrum. -/
def sourceFiniteSpectrumSelfAdjoint (T : H →L[ℂ] H) : Prop :=
  T.adjoint = T ∧ (spectrum ℂ T).Finite

/-- Unweighted finite sums of the literal `|A ⊗ I - I ⊗ Aᵀ|^q` costs. -/
def sourceCfcFiniteOrderCone (q : ℝ) :
    Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {C | ∃ n : ℕ, ∃ A : Fin n → H →L[ℂ] H,
    (∀ i, sourceFiniteSpectrumSelfAdjoint (A i)) ∧
    C = ∑ i : Fin n, sourceTwoLevelFunctionalCost q (A i)}

/-- The non-strict all-large-exponents endpoint of the CFC finite-cost cone. -/
def sourceCfcLiteralEndpoint :
    Set (sourceHilbert H →L[ℂ] sourceHilbert H) :=
  {C | sourceOperatorNonnegative C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      ∃ B ∈ sourceCfcFiniteOrderCone (H := H) q, ‖C - B‖ ≤ ε}

theorem sourceTwoLevel_mem_cfcFiniteOrderCone
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) (q : ℝ) (hq : 0 < q) :
    sourceTensorEdge P (1 - P) ∈ sourceCfcFiniteOrderCone (H := H) q := by
  have hFinite : (spectrum ℂ P).Finite :=
    (show IsIdempotentElem P from hP).finite_spectrum ℂ
  refine ⟨1, ![P], ?_, ?_⟩
  · intro i
    fin_cases i
    exact ⟨hAdj, hFinite⟩
  · simpa [sourceTwoLevelFunctionalCost_eq_edge P hP hAdj q hq]

theorem sourceTwoLevel_mem_cfcLiteralEndpoint
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) :
    sourceTensorEdge P (1 - P) ∈ sourceCfcLiteralEndpoint (H := H) := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp [mul_sub, sub_mul, hP]
  have hPQ : P * (1 - P) = 0 := by simp [mul_sub, hP]
  have hQP : (1 - P) * P = 0 := by simp [sub_mul, hP]
  have hQAdj : (1 - P).adjoint = 1 - P := by
    simp [hAdj, ContinuousLinearMap.adjoint_one]
  have hDsq : sourceTensorEdge P (1 - P) * sourceTensorEdge P (1 - P) =
      sourceTensorEdge P (1 - P) :=
    sourceTensorEdge_idempotent P (1 - P) hP hQ hPQ hQP
  have hDsa : sourceIsSelfAdjoint (sourceTensorEdge P (1 - P)) :=
    sourceTensorEdge_selfadjoint P (1 - P) hAdj hQAdj
  have hOrder : sourceOperatorNonnegative (sourceTensorEdge P (1 - P)) := by
    letI : InnerProductSpace ℂ (sourceHilbert H) := inferInstance
    have hDstar : star (sourceTensorEdge P (1 - P)) =
        sourceTensorEdge P (1 - P) := hDsa
    have h := star_mul_self_nonneg (sourceTensorEdge P (1 - P))
    change (0 : sourceHilbert H →L[ℂ] sourceHilbert H) ≤
      sourceTensorEdge P (1 - P)
    rwa [hDstar, hDsq] at h
  refine ⟨hOrder, ?_⟩
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro q hq
  refine ⟨sourceTensorEdge P (1 - P),
    sourceTwoLevel_mem_cfcFiniteOrderCone P hP hAdj q
      (lt_of_lt_of_le (by norm_num) hq), ?_⟩
  simpa using (le_of_lt hε)

theorem sourceRankOneEdge_mem_cfcLiteralEndpoint
    (u : H) (hu : ‖u‖ = 1) :
    sourceRankOneEdge u ∈ sourceCfcLiteralEndpoint (H := H) := by
  have hP : rankOne ℂ u u * rankOne ℂ u u = rankOne ℂ u u :=
    isIdempotentElem_rankOne_self hu
  have hAdj : (rankOne ℂ u u).adjoint = rankOne ℂ u u := by simp
  exact sourceTwoLevel_mem_cfcLiteralEndpoint (rankOne ℂ u u) hP hAdj

theorem sourceCfcLiteralEndpoint_ne_closed_orthPairCone
    (hInfinite : ¬ FiniteDimensional ℂ H) :
    sourceCfcLiteralEndpoint (H := H) ≠
      closure (sourceOrthPairConeLiteral (H := H)) := by
  obtain ⟨u, hu⟩ := exists_unit_vector_of_infinite_dim hInfinite
  intro hEq
  have hMem : sourceRankOneEdge u ∈ sourceCfcLiteralEndpoint (H := H) :=
    sourceRankOneEdge_mem_cfcLiteralEndpoint u hu
  have hNot : sourceRankOneEdge u ∉
      closure (sourceOrthPairConeLiteral (H := H)) := by
    simpa only [← sourceOrthPairCone_eq_literal (H := H)] using
      sourceRankOneEdge_not_mem_orthPairClosure hInfinite u hu
  exact hNot (hEq ▸ hMem)

theorem exists_sourceCfcLiteralEndpoint_distance_one_from_orthPairClosure
    (hInfinite : ¬ FiniteDimensional ℂ H) :
    ∃ T : sourceHilbert H →L[ℂ] sourceHilbert H,
      T ∈ sourceCfcLiteralEndpoint (H := H) ∧
      Metric.infDist T (closure (sourceOrthPairConeLiteral (H := H))) = 1 := by
  obtain ⟨u, hu⟩ := exists_unit_vector_of_infinite_dim hInfinite
  exact ⟨sourceRankOneEdge u, sourceRankOneEdge_mem_cfcLiteralEndpoint u hu,
    by simpa only [← sourceOrthPairCone_eq_literal (H := H)] using
      sourceRankOneEdge_infDist_orthPairClosure_eq_one hInfinite u hu⟩

end

end QuantumTransportEndpoint
