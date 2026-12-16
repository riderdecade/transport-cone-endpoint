import TransportConeEndpoint.SourceCompletionAdd
/-! A finite spectral cost formed on the algebraic tensor before passing to
its Hilbert completion. This is shown equal to the original completed-block
definition, with no change to the cost cone. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable def sourceGAlgebraic (q : ℝ) (A : FiniteSpectralData H) :
    sourceHilbert H →L[ℂ] sourceHilbert H :=
  (∑ i : Fin A.n, ∑ j : Fin A.n,
    (((|A.eigenvalue i - A.eigenvalue j| ^ q : ℝ) : ℂ) •
      TensorProduct.mapL (A.projection i)
        (dualTranspose (A.projection j)))).completion

theorem sourceGAlgebraic_eq_sourceG (q : ℝ) (A : FiniteSpectralData H) :
    sourceGAlgebraic q A = sourceG q A := by
  unfold sourceGAlgebraic sourceG sourceSpectralBlock
  rw [sourceTensor_completion_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceTensor_completion_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact sourceTensor_completion_smul _ _

end QuantumTransportEndpoint
