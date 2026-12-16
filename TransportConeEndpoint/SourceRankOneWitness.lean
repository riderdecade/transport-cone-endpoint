import TransportConeEndpoint.SourceEdgeInfiniteEigen
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The rank-one left projection and infinite conjugate right block. -/

namespace QuantumTransportEndpoint

open InnerProductSpace Module End

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem dualTranspose_rankOne_self (u : H) (φ : StrongDual ℂ H) :
    dualTranspose (rankOne ℂ u u) φ = φ u • toDual ℂ H u := by
  ext x
  simp [dualTranspose_apply, rankOne_apply, toDual_apply_apply, mul_comm]

theorem finite_range_dualTranspose_rankOne_self (u : H) :
    FiniteDimensional ℂ (dualTranspose (rankOne ℂ u u)).toLinearMap.range := by
  have hle : (dualTranspose (rankOne ℂ u u)).toLinearMap.range ≤
      Submodule.span ℂ ({toDual ℂ H u} : Set (StrongDual ℂ H)) := by
    rintro φ ⟨ψ, rfl⟩
    change dualTranspose (rankOne ℂ u u) ψ ∈ _
    rw [dualTranspose_rankOne_self]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton (toDual ℂ H u)))
  exact Submodule.finiteDimensional_of_le hle

theorem infinite_ker_dualTranspose_rankOne_self
    (hInfinite : ¬ FiniteDimensional ℂ H) (u : H) (hu : ‖u‖ = 1) :
    ¬ FiniteDimensional ℂ (dualTranspose (rankOne ℂ u u)).toLinearMap.ker := by
  intro hKer
  let T := (dualTranspose (rankOne ℂ u u)).toLinearMap
  letI : FiniteDimensional ℂ T.ker := hKer
  letI : FiniteDimensional ℂ T.range :=
    finite_range_dualTranspose_rankOne_self u
  have hP : rankOne ℂ u u * rankOne ℂ u u = rankOne ℂ u u :=
    isIdempotentElem_rankOne_self hu
  have hT (φ : StrongDual ℂ H) : T (T φ) = T φ := by
    change dualTranspose (rankOne ℂ u u)
      (dualTranspose (rankOne ℂ u u) φ) = dualTranspose (rankOne ℂ u u) φ
    rw [← ContinuousLinearMap.mul_apply, ← dualTranspose_mul, hP]
  have htop : T.ker ⊔ T.range = ⊤ := by
    apply top_unique
    intro φ _
    apply Submodule.mem_sup.mpr
    refine ⟨φ - T φ, ?_, T φ, ⟨φ, rfl⟩, by abel⟩
    change T (φ - T φ) = 0
    -- The rank-one transpose is idempotent when u is a unit vector.
    simp [hT]
  haveI : FiniteDimensional ℂ (⊤ : Submodule ℂ (StrongDual ℂ H)) := by
    rw [← htop]
    infer_instance
  have hDual : FiniteDimensional ℂ (StrongDual ℂ H) :=
    LinearEquiv.finiteDimensional (Submodule.topEquiv)
  have hH : FiniteDimensional ℂ H := by
    letI : FiniteDimensional ℂ (StrongDual ℂ H) := hDual
    let e : StrongDual ℂ H →ₛₗ[starRingEnd ℂ] H :=
      (toDual ℂ H).symm.toLinearEquiv.toLinearMap
    exact Module.Finite.of_surjective e (toDual ℂ H).symm.surjective
  exact hInfinite hH

theorem dualTranspose_one_sub (P : H →L[ℂ] H) :
    dualTranspose (1 - P) = 1 - dualTranspose P := by
  ext φ x
  simp [dualTranspose_apply, ContinuousLinearMap.sub_apply]

theorem sourceTensorEdge_rankOne_infinite_one_eigenspace
    (hInfinite : ¬ FiniteDimensional ℂ H) (u : H) (hu : ‖u‖ = 1) :
    ¬ FiniteDimensional ℂ
      (eigenspace
        (sourceTensorEdge (rankOne ℂ u u) (1 - rankOne ℂ u u)).toLinearMap
        (1 : ℂ)) := by
  let P : H →L[ℂ] H := rankOne ℂ u u
  let Q : H →L[ℂ] H := 1 - P
  have hPu : P u = u := by
    simp [P, rankOne_apply, inner_self_eq_norm_sq_to_K, hu]
  have hQu : Q u = 0 := by simp [Q, hPu]
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hV : ¬ FiniteDimensional ℂ
      (↥(eigenspace (dualTranspose Q).toLinearMap (1 : ℂ) ⊓
        LinearMap.ker (dualTranspose P).toLinearMap)) := by
    intro hFin
    let V : Submodule ℂ (StrongDual ℂ H) :=
      eigenspace (dualTranspose Q).toLinearMap (1 : ℂ) ⊓
        LinearMap.ker (dualTranspose P).toLinearMap
    letI : FiniteDimensional ℂ V := hFin
    have hle : LinearMap.ker (dualTranspose P).toLinearMap ≤ V := by
      intro φ hφ
      have hPφ : dualTranspose P φ = 0 := LinearMap.mem_ker.mp hφ
      have hQφ : dualTranspose Q φ = φ := by
        change dualTranspose (1 - P) φ = φ
        rw [dualTranspose_one_sub]
        simp [hPφ]
      exact ⟨by apply mem_eigenspace_iff.mpr; simpa using hQφ, hφ⟩
    have hKer : FiniteDimensional ℂ
        (dualTranspose P).toLinearMap.ker :=
      Submodule.finiteDimensional_of_le hle
    exact infinite_ker_dualTranspose_rankOne_self hInfinite u hu hKer
  exact sourceTensorEdge_infinite_one_eigenspace P Q u hu0 hPu hQu hV

theorem sourceTensorEdge_rankOne_idempotent
    (u : H) (hu : ‖u‖ = 1) :
    let P : H →L[ℂ] H := rankOne ℂ u u
    sourceTensorEdge P (1 - P) * sourceTensorEdge P (1 - P) =
      sourceTensorEdge P (1 - P) := by
  dsimp
  let P : H →L[ℂ] H := rankOne ℂ u u
  let Q : H →L[ℂ] H := 1 - P
  have hP : P * P = P := isIdempotentElem_rankOne_self hu
  have hQ : Q * Q = Q := by
    dsimp [Q]
    simp [mul_sub, sub_mul, hP]
  have hPQ : P * Q = 0 := by
    dsimp [Q]
    simp [mul_sub, hP]
  have hQP : Q * P = 0 := by
    dsimp [Q]
    simp [sub_mul, hP]
  exact sourceTensorEdge_idempotent P Q hP hQ hPQ hQP

end QuantumTransportEndpoint
