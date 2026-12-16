import TransportConeEndpoint.SourceTwoLevelIdentity
/-! The two-level projection edge belongs to every positive-order source cost
cone and satisfies the literal eventual all-exponents approximation clause. -/

namespace QuantumTransportEndpoint

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceTwoLevel_mem_finiteOrderCone
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) (q : ℝ) (hq : 0 < q) :
    sourceTensorEdge P (1 - P) ∈ sourceFiniteOrderCone (H := H) q := by
  refine ⟨1, ![twoLevelData P hP hAdj], ![1], ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num
  · simp [sourceG_twoLevel_eq_edge P hP hAdj q hq]

theorem sourceTwoLevel_tail
    (P : H →L[ℂ] H) (hP : P * P = P)
    (hAdj : P.adjoint = P) :
    ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      ∃ B ∈ sourceFiniteOrderCone (H := H) q,
        ‖sourceTensorEdge P (1 - P) - B‖ < ε := by
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro q hq
  refine ⟨sourceTensorEdge P (1 - P), ?_, ?_⟩
  · exact sourceTwoLevel_mem_finiteOrderCone P hP hAdj q (lt_of_lt_of_le (by norm_num) hq)
  · simpa using hε

end QuantumTransportEndpoint
