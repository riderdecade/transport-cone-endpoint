import TransportConeEndpoint.SourceEndpointDefinitions
/-! Norm closure of the literal source endpoint predicate. -/

namespace QuantumTransportEndpoint

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem sourcePositive_isClosed :
    IsClosed {C : sourceHilbert H →L[ℂ] sourceHilbert H | sourcePositive C} := by
  have hEval (x : sourceHilbert H) :
      Continuous (fun C : sourceHilbert H →L[ℂ] sourceHilbert H => C x) := by
    exact (ContinuousLinearMap.apply ℂ (sourceHilbert H) x).continuous
  have hSym : IsClosed
      {C : sourceHilbert H →L[ℂ] sourceHilbert H |
        ∀ x y : sourceHilbert H, ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ} := by
    have h : IsClosed
        (⋂ x : sourceHilbert H, ⋂ y : sourceHilbert H,
          {C : sourceHilbert H →L[ℂ] sourceHilbert H |
            ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ}) := by
      apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro y
      have hLeft : Continuous
          (fun C : sourceHilbert H →L[ℂ] sourceHilbert H => ⟪C x, y⟫_ℂ) :=
        Continuous.inner (𝕜 := ℂ) (hEval x) continuous_const
      have hRight : Continuous
          (fun C : sourceHilbert H →L[ℂ] sourceHilbert H => ⟪x, C y⟫_ℂ) :=
        Continuous.inner (𝕜 := ℂ)
          (continuous_const : Continuous
            (fun _ : sourceHilbert H →L[ℂ] sourceHilbert H => x)) (hEval y)
      exact isClosed_eq hLeft hRight
    simpa only [Set.iInter_ofPred] using h
  have hPos : IsClosed
      {C : sourceHilbert H →L[ℂ] sourceHilbert H |
        ∀ x : sourceHilbert H, 0 ≤ (⟪x, C x⟫_ℂ).re} := by
    have h : IsClosed
        (⋂ x : sourceHilbert H,
          {C : sourceHilbert H →L[ℂ] sourceHilbert H |
            0 ≤ (⟪x, C x⟫_ℂ).re}) := by
      apply isClosed_iInter
      intro x
      have hInner : Continuous
          (fun C : sourceHilbert H →L[ℂ] sourceHilbert H => ⟪x, C x⟫_ℂ) :=
        Continuous.inner (𝕜 := ℂ)
          (continuous_const : Continuous
            (fun _ : sourceHilbert H →L[ℂ] sourceHilbert H => x)) (hEval x)
      exact isClosed_le continuous_const (Complex.continuous_re.comp hInner)
    simpa only [Set.iInter_ofPred] using h
  have hBoth := hSym.inter hPos
  convert hBoth using 1
  ext C
  simp [sourcePositive]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem sourceEndpoint_isClosed :
    IsClosed (sourceEndpoint (H := H)) := by
  apply isClosed_of_closure_subset
  intro C hC
  have hPositive : sourcePositive C := by
    have hSub : sourceEndpoint (H := H) ⊆
        {T : sourceHilbert H →L[ℂ] sourceHilbert H | sourcePositive T} := by
      intro T hT
      exact hT.1
    exact sourcePositive_isClosed.closure_subset (closure_mono hSub hC)
  refine ⟨hPositive, ?_⟩
  intro ε hε
  obtain ⟨D, hD, hCD⟩ := (Metric.mem_closure_iff.mp hC)
    (ε / 2) (by positivity)
  obtain ⟨q₀, hq₀, hTail⟩ := hD.2 (ε / 2) (by positivity)
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq
  obtain ⟨B, hB, hDB⟩ := hTail q hq
  refine ⟨B, hB, ?_⟩
  have hCD' : ‖C - D‖ < ε / 2 := by simpa only [dist_eq_norm] using hCD
  have hCB : ‖C - B‖ ≤ ‖C - D‖ + ‖D - B‖ := by
    calc
      ‖C - B‖ = ‖(C - D) + (D - B)‖ := by congr 1; abel
      _ ≤ ‖C - D‖ + ‖D - B‖ := norm_add_le _ _
  exact lt_of_le_of_lt hCB (by linarith)

end QuantumTransportEndpoint
