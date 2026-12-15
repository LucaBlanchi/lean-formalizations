module

public import Matrices.PrescribedRealization

@[expose] public section
namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι κ K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace K]

omit [DecidableEq ι] in
theorem rectangular_intertwine {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (e : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (h : ∀ x,e (B *ᵥ x) = A *ᵥ e x) :
    A * LinearMap.toMatrix' e.toLinearMap = LinearMap.toMatrix' e.toLinearMap * B := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  exact (h x).symm

theorem coord_units (e : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (i : ι ≃ κ) :
    IsUnit ((LinearMap.toMatrix' e.toLinearMap).submatrix id i) := by
  let Q := LinearMap.toMatrix' e.symm.toLinearMap
  have he : LinearMap.toMatrix' e.toLinearMap * Q = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,LinearMap.toMatrix'_mulVec]
    simp [Q,LinearMap.toMatrix'_mulVec]
  apply isUnit_of_mul_isUnit_left (y := Q.submatrix i id)
  rw [← Matrix.submatrix_mul _ _ _ _ _ i.bijective,he,Matrix.submatrix_id_id]
  exact isUnit_one

theorem Realization.bound {p : ℝ[X]} {a : ℕ} {B : Matrix κ κ ℝ} (R : Central B K)
    {ν : Measure K}
    (h : Realization p a ν B.mulVec (fun k => (R.act k).mulVec))
    (hs : p.Separable) {n : ℕ} (hn : Fintype.card κ ≤ n) {T : ℝ} (ht : 0 < T) :
    R.bound ν T (cost n p.natDegree * archFactor p a T) := by
  obtain ⟨ι,fi,de,J,m,σ,s,A,L,e,j,ho,hj,ha,hb⟩ := h
  have hcard : Fintype.card ι = Fintype.card κ := by
    simpa using e.symm.finrank_eq
  let i := Fintype.equivOfCardEq hcard
  let P := (coord_units e i).unit
  apply Central.bound_transfer (ho.estimate hs n (hcard.le.trans hn) T ht) P i _ hj
  · intro k
    have hh := congrArg (fun M : Matrix ι κ ℝ => Matrix.submatrix M id i)
      (rectangular_intertwine e (hb k))
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ i _ i.bijective,Matrix.submatrix_id_id] at hh
    exact hh
  have hh := congrArg (fun M : Matrix ι κ ℝ => Matrix.submatrix M id i) (rectangular_intertwine e ha)
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ i _ i.bijective,Matrix.submatrix_id_id] at hh
  exact hh

end
end Matrices.Prescribed
