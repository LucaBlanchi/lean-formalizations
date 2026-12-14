module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import AiMath.QuantumCubeProjection
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The nontrivial restriction step in compression, in finite real coordinates.
The principal-matrix bound is stated as its quadratic-form consequence on
vectors supported on A; it is not the final restriction estimate itself. -/
theorem projection_restriction_energy {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (hPs : P.IsSymm) (hPi : P*P=P)
    (A : Finset Ω) (β : ℝ) (hβ : 0 ≤ β)
    (hprincipal : ∀ v : Ω → ℝ, (∀ x ∉ A, v x=0) →
      v ⬝ᵥ (P *ᵥ v) ≤ β * (v ⬝ᵥ v))
    (g : Ω → ℝ) (hg : P *ᵥ g = g) :
    (∑ x ∈ A, (g x)^2) ≤ β * ∑ x, (g x)^2 := by
  let v : Ω → ℝ := fun x => if x ∈ A then g x else 0
  let m : ℝ := ∑ x ∈ A, (g x)^2
  let total : ℝ := ∑ x, (g x)^2
  have hv : ∀ x ∉ A, v x=0 := by intro x hx; simp [v,hx]
  have hvv : v ⬝ᵥ v = m := by simp [v,m,dotProduct,pow_two]
  have hgv : g ⬝ᵥ v = m := by simp [v,m,dotProduct,pow_two]
  have hgpv : g ⬝ᵥ (P *ᵥ v) = m := by
    rw [hPs.dotProduct_mulVec_comm, hg]
    simpa only [dotProduct_comm] using hgv
  have hppv : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [hPs.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hPi]
  have hb : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ β*m := by
    rw [hppv]
    simpa [hvv] using hprincipal v hv
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (P *ᵥ v)
  have hc' : m^2 ≤ total*((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) := by
    rw [← hgpv]
    simpa only [dotProduct,total,pow_two] using hc
  have ht : 0 ≤ total := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm : 0 ≤ m := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh := hc'.trans (mul_le_mul_of_nonneg_left hb ht)
  change m ≤ β*total
  by_cases hm0 : m=0
  · rw [hm0]; exact mul_nonneg hβ ht
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hh' : m*m ≤ (β*total)*m := by nlinarith only [hh]
    exact le_of_mul_le_mul_right hh' hmpos

end AiMath.Quantum
