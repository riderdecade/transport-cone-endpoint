import TransportConeEndpoint.InfiniteProjectionGap
/-! An operator with an infinite-dimensional nonzero eigenspace cannot be
compact. The ambient Hilbert space remains an abstract parameter here. -/

namespace QuantumTransportEndpoint

open Module End

theorem noncompact_of_infinite_one_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (T : E →L[ℂ] E)
    (hInfinite : ¬ FiniteDimensional ℂ
      (eigenspace T.toLinearMap (1 : ℂ))) :
    ¬ IsCompactOperator T := by
  intro hCompact
  exact hInfinite (ContinuousLinearMap.finite_dimensional_eigenspace
    hCompact (1 : ℂ) one_ne_zero)

end QuantumTransportEndpoint
