import TransportConeEndpoint.SourceTwoLevelCost
/-! Scalar zero on source completed-tensor operators, with the source
Hilbert-space instance fixed explicitly. -/

namespace QuantumTransportEndpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem sourceOperator_zero_smul
    (T : sourceHilbert H →L[ℂ] sourceHilbert H) :
    (0 : ℂ) • T = 0 := by
  ext x
  exact zero_smul ℂ (T x)

theorem sourceOperator_two_zero_terms
    (A B C D : sourceHilbert H →L[ℂ] sourceHilbert H) :
    (0 : ℂ) • A + B + (C + (0 : ℂ) • D) = B + C := by
  rw [sourceOperator_zero_smul, sourceOperator_zero_smul]
  simp

end QuantumTransportEndpoint
