import TransportConeEndpoint.SourceOrthPairCone
import TransportConeEndpoint.InfiniteProjectionGap
/-! The literal source orthogonal-pair cone has compact norm closure. -/

namespace QuantumTransportEndpoint

open Module End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceOrthPairCone_closure_compact
    {F : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hF : F ∈ closure (sourceOrthPairCone (H := H))) :
    IsCompactOperator F := by
  have hSubset : sourceOrthPairCone (H := H) ⊆
      {G : sourceHilbert H →L[ℂ] sourceHilbert H | IsCompactOperator G} := by
    intro G hG
    exact compact_of_mem_sourceOrthPairCone hG
  have hFc : F ∈ closure
      {G : sourceHilbert H →L[ℂ] sourceHilbert H | IsCompactOperator G} :=
    closure_mono hSubset hF
  simpa only [isClosed_setOfPred_isCompactOperator.closure_eq, Set.mem_ofPred_eq]
    using hFc

theorem sourceOrthPairCone_not_mem_closure_of_noncompact
    (T : sourceHilbert H →L[ℂ] sourceHilbert H)
    (hNoncompact : ¬ IsCompactOperator T) :
    T ∉ closure (sourceOrthPairCone (H := H)) := by
  intro hT
  exact hNoncompact (sourceOrthPairCone_closure_compact hT)

end QuantumTransportEndpoint
