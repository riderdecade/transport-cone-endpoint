import TransportConeEndpoint.SourcePositiveCone
/-! Finite-conic-sum operations in the source spectral model. -/

namespace QuantumTransportEndpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private theorem sourceCLM_smul_add (r : ℂ)
    (A B : sourceHilbert H →L[ℂ] sourceHilbert H) :
    r • (A + B) = r • A + r • B := by
  exact smul_add r A B

private theorem sourceCLM_smul_smul (r s : ℂ)
    (A : sourceHilbert H →L[ℂ] sourceHilbert H) :
    r • (s • A) = (r * s) • A := by
  exact smul_smul r s A

private theorem sourceCLM_smul_sum {ι : Type*} (r : ℂ) (s : Finset ι)
    (f : ι → sourceHilbert H →L[ℂ] sourceHilbert H) :
    r • (∑ i ∈ s, f i) = ∑ i ∈ s, r • f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h : r • (0 : sourceHilbert H →L[ℂ] sourceHilbert H) =
          r • (0 : sourceHilbert H →L[ℂ] sourceHilbert H) +
          r • (0 : sourceHilbert H →L[ℂ] sourceHilbert H) := by
        simpa only [add_zero] using sourceCLM_smul_add r
          (0 : sourceHilbert H →L[ℂ] sourceHilbert H) 0
      have h' : r • (0 : sourceHilbert H →L[ℂ] sourceHilbert H) + 0 =
          r • (0 : sourceHilbert H →L[ℂ] sourceHilbert H) +
          r • (0 : sourceHilbert H →L[ℂ] sourceHilbert H) := by
        simpa only [add_zero] using h
      exact (add_left_cancel h').symm
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [sourceCLM_smul_add, ih]

theorem zero_mem_sourceFiniteOrderCone (q : ℝ) :
    (0 : sourceHilbert H →L[ℂ] sourceHilbert H) ∈
      sourceFiniteOrderCone (H := H) q := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · simp

theorem sourceFiniteOrderCone_add (q : ℝ)
    {C D : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : C ∈ sourceFiniteOrderCone (H := H) q)
    (hD : D ∈ sourceFiniteOrderCone (H := H) q) :
    C + D ∈ sourceFiniteOrderCone (H := H) q := by
  rcases hC with ⟨n, A, c, hc, hC⟩
  rcases hD with ⟨m, B, d, hd, hD⟩
  refine ⟨n + m, Fin.append A B, Fin.append c d, ?_, ?_⟩
  · intro i
    exact Fin.addCases
      (fun j => by simpa using hc j)
      (fun j => by simpa using hd j) i
  · rw [hC, hD]
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem sourceFiniteOrderCone_nonneg_smul (q : ℝ) (r : ℝ) (hr : 0 ≤ r)
    {C : sourceHilbert H →L[ℂ] sourceHilbert H}
    (hC : C ∈ sourceFiniteOrderCone (H := H) q) :
    (r : ℂ) • C ∈ sourceFiniteOrderCone (H := H) q := by
  rcases hC with ⟨n, A, c, hc, hC⟩
  refine ⟨n, A, fun i => r * c i, ?_, ?_⟩
  · intro i
    exact mul_nonneg hr (hc i)
  · rw [hC]
    rw [sourceCLM_smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.ofReal_mul, sourceCLM_smul_smul]

end QuantumTransportEndpoint
