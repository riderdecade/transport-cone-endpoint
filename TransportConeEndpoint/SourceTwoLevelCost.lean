import TransportConeEndpoint.SourceEndpointDefinitions
/-! The two-level observable supplies the infinite-rank endpoint witness. -/

namespace QuantumTransportEndpoint

open InnerProductSpace UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable def twoLevelData (P : H →L[ℂ] H)
    (hP : P * P = P) (hAdj : P.adjoint = P) : FiniteSpectralData H := by
  let Q : H →L[ℂ] H := 1 - P
  have hQ : Q * Q = Q := by dsimp [Q]; simp [mul_sub, sub_mul, hP]
  have hQAdj : Q.adjoint = Q := by
    dsimp [Q]
    simp [hAdj, ContinuousLinearMap.adjoint_one]
  have hPQ : P * Q = 0 := by dsimp [Q]; simp [mul_sub, hP]
  have hQP : Q * P = 0 := by dsimp [Q]; simp [sub_mul, hP]
  refine {
    n := 2
    eigenvalue := ![1, 0]
    projection := ![P, Q]
    idempotent := ?_
    selfAdjoint := ?_
    orthogonal := ?_
    complete := ?_
  }
  · intro i
    fin_cases i
    · exact hP
    · exact hQ
  · intro i
    fin_cases i
    · exact hAdj
    · exact hQAdj
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hPQ, hQP]
  · simp [Fin.sum_univ_two, Q]

end QuantumTransportEndpoint
