import TransportConeEndpoint.SourceCompletionAdd
import Mathlib.Analysis.InnerProductSpace.Completion

/-! A symmetric bounded operator remains symmetric after passing to the
Hilbert completion. -/

namespace QuantumTransportEndpoint

open UniformSpace InnerProductSpace

theorem completion_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E)
    (hA : ∀ x y : E, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ)
    (x y : Completion E) :
    ⟪A.completion x, y⟫_ℂ = ⟪x, A.completion y⟫_ℂ := by
  refine Completion.ext'
    (f := fun z => ⟪A.completion x, z⟫_ℂ)
    (g := fun z => ⟪x, A.completion z⟫_ℂ)
    (by fun_prop) (by fun_prop) ?_ y
  intro u
  refine Completion.ext'
    (f := fun z => ⟪A.completion z, (u : Completion E)⟫_ℂ)
    (g := fun z => ⟪z, A.completion (u : Completion E)⟫_ℂ)
    (by fun_prop) (by fun_prop) ?_ x
  intro v
  simpa only [ContinuousLinearMap.completion_apply_coe,
    Completion.inner_coe] using hA v u

end QuantumTransportEndpoint
