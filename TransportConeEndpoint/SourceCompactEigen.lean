import TransportConeEndpoint.SourceClosedConeCompact
import TransportConeEndpoint.GenericCompactEigen
/-! A compact source-tensor operator has finite-dimensional nonzero
eigenspaces. -/

namespace QuantumTransportEndpoint

open Module End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceCompact_finite_one_eigenspace
    (T : sourceHilbert H →L[ℂ] sourceHilbert H)
    (hCompact : IsCompactOperator T) :
    FiniteDimensional ℂ (eigenspace T.toLinearMap (1 : ℂ)) := by
  exact ContinuousLinearMap.finite_dimensional_eigenspace
    (E := sourceHilbert H) hCompact (1 : ℂ) one_ne_zero

end QuantumTransportEndpoint
