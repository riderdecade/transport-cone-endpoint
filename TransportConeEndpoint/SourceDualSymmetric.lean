import TransportConeEndpoint.SourceTensorSymmetric
/-! Self-adjoint operators act symmetrically on the conjugate Hilbert factor
through the source transpose. -/

namespace QuantumTransportEndpoint

open InnerProductSpace
open UniformSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem inner_toDual_toDual (x y : H) :
    ⟪toDual ℂ H x, toDual ℂ H y⟫_ℂ = ⟪y, x⟫_ℂ := by
  change ⟪(toDual ℂ H).symm (toDual ℂ H y),
    (toDual ℂ H).symm (toDual ℂ H x)⟫_ℂ = ⟪y, x⟫_ℂ
  simp

theorem dualTranspose_symmetric
    (T : H →L[ℂ] H) (hT : T.adjoint = T)
    (φ ψ : StrongDual ℂ H) :
    ⟪dualTranspose T φ, ψ⟫_ℂ = ⟪φ, dualTranspose T ψ⟫_ℂ := by
  obtain ⟨x, rfl⟩ := (toDual ℂ H).surjective φ
  obtain ⟨y, rfl⟩ := (toDual ℂ H).surjective ψ
  simp only [dualTranspose_toDual, hT]
  rw [inner_toDual_toDual, inner_toDual_toDual]
  simpa [hT] using (T.adjoint_inner_left x y).symm

theorem sourceTensorEdge_symmetric
    (P Q : H →L[ℂ] H)
    (hP : P.adjoint = P) (hQ : Q.adjoint = Q)
    (x y : sourceHilbert H) :
    ⟪sourceTensorEdge P Q x, y⟫_ℂ =
      ⟪x, sourceTensorEdge P Q y⟫_ℂ := by
  have hPs (a b : H) : ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ := by
    simpa [hP] using (P.adjoint_inner_left b a)
  have hQs (a b : H) : ⟪Q a, b⟫_ℂ = ⟪a, Q b⟫_ℂ := by
    simpa [hQ] using (Q.adjoint_inner_left b a)
  exact completedTensorBlockEdge_symmetric P Q
    (dualTranspose P) (dualTranspose Q)
    hPs hQs (dualTranspose_symmetric P hP) (dualTranspose_symmetric Q hQ) x y

end QuantumTransportEndpoint
