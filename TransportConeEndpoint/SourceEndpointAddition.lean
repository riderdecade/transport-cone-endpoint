import TransportConeEndpoint.SourceFiniteConeOperations
import TransportConeEndpoint.SourceLiteralEndpoint
/-! Addition in the source endpoint cone with the original tail quantifiers. -/

namespace QuantumTransportEndpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem sourceEndpoint_add
    {C D : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : C ∈ sourceEndpoint (H := H))
    (hD : D ∈ sourceEndpoint (H := H)) :
    C + D ∈ sourceEndpoint (H := H) := by
  refine ⟨sourcePositive_add hC.1 hD.1, ?_⟩
  intro ε hε
  obtain ⟨qC, hqC, hTailC⟩ := hC.2 (ε / 2) (by positivity)
  obtain ⟨qD, hqD, hTailD⟩ := hD.2 (ε / 2) (by positivity)
  refine ⟨max qC qD, lt_of_lt_of_le hqC (le_max_left _ _), ?_⟩
  intro q hq
  obtain ⟨B, hB, hCB⟩ := hTailC q ((le_max_left _ _).trans hq)
  obtain ⟨E, hE, hDE⟩ := hTailD q ((le_max_right _ _).trans hq)
  refine ⟨B + E, sourceFiniteOrderCone_add q hB hE, ?_⟩
  have hNorm : ‖(C + D) - (B + E)‖ ≤ ‖C - B‖ + ‖D - E‖ := by
    calc
      ‖(C + D) - (B + E)‖ = ‖(C - B) + (D - E)‖ := by congr 1; abel
      _ ≤ ‖C - B‖ + ‖D - E‖ := norm_add_le _ _
  exact lt_of_le_of_lt hNorm (by linarith)

theorem sourceUnweightedFiniteOrderCone_add (q : ℝ)
    {C D : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : C ∈ sourceUnweightedFiniteOrderCone (H := H) q)
    (hD : D ∈ sourceUnweightedFiniteOrderCone (H := H) q) :
    C + D ∈ sourceUnweightedFiniteOrderCone (H := H) q := by
  rcases hC with ⟨n, A, hC⟩
  rcases hD with ⟨m, B, hD⟩
  refine ⟨n + m, Fin.append A B, ?_⟩
  rw [hC, hD]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem zero_mem_sourceUnweightedFiniteOrderCone (q : ℝ) :
    (0 : sourceHilbert H →L[ℂ] sourceHilbert H) ∈
      sourceUnweightedFiniteOrderCone (H := H) q := by
  refine ⟨0, Fin.elim0, ?_⟩
  simp

theorem zero_mem_sourceLiteralEndpoint :
    (0 : sourceHilbert H →L[ℂ] sourceHilbert H) ∈
      sourceLiteralEndpoint (H := H) := by
  refine ⟨sourcePositive_zero, ?_⟩
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro q hq
  refine ⟨0, zero_mem_sourceUnweightedFiniteOrderCone q, ?_⟩
  simpa using (le_of_lt hε)

theorem sourceLiteralEndpoint_add
    {C D : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : C ∈ sourceLiteralEndpoint (H := H))
    (hD : D ∈ sourceLiteralEndpoint (H := H)) :
    C + D ∈ sourceLiteralEndpoint (H := H) := by
  refine ⟨sourcePositive_add hC.1 hD.1, ?_⟩
  intro ε hε
  obtain ⟨qC, hqC, hTailC⟩ := hC.2 (ε / 2) (by positivity)
  obtain ⟨qD, hqD, hTailD⟩ := hD.2 (ε / 2) (by positivity)
  refine ⟨max qC qD, lt_of_lt_of_le hqC (le_max_left _ _), ?_⟩
  intro q hq
  obtain ⟨B, hB, hCB⟩ := hTailC q ((le_max_left _ _).trans hq)
  obtain ⟨E, hE, hDE⟩ := hTailD q ((le_max_right _ _).trans hq)
  refine ⟨B + E, sourceUnweightedFiniteOrderCone_add q hB hE, ?_⟩
  have hNorm : ‖(C + D) - (B + E)‖ ≤ ‖C - B‖ + ‖D - E‖ := by
    calc
      ‖(C + D) - (B + E)‖ = ‖(C - B) + (D - E)‖ := by congr 1; abel
      _ ≤ ‖C - B‖ + ‖D - E‖ := norm_add_le _ _
  exact hNorm.trans (by linarith)

end QuantumTransportEndpoint
