module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Int.GCD
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices
open Matrix
open scoped Kronecker
variable {k l : ℕ}

def sylvesterMatrix {R : Type*} [CommRing R] (B : Matrix (Fin k) (Fin k) R)
    (C : Matrix (Fin l) (Fin l) R) : Matrix (Fin l × Fin k) (Fin l × Fin k) R :=
  Cᵀ ⊗ₖ (1 : Matrix (Fin k) (Fin k) R) - (1 : Matrix (Fin l) (Fin l) R) ⊗ₖ B

theorem sylvesterMatrix_apply {R : Type*} [CommRing R] (B : Matrix (Fin k) (Fin k) R)
    (C : Matrix (Fin l) (Fin l) R) (X : Matrix (Fin k) (Fin l) R) :
    sylvesterMatrix B C *ᵥ vec X = vec (X * C - B * X) := by
  rw [sylvesterMatrix,sub_mulVec,kronecker_mulVec_vec,kronecker_mulVec_vec,
    Matrix.one_mul,transpose_transpose,transpose_one,Matrix.mul_one,vec_sub]

theorem gcd_order_bound {a b : ℤ} {d : ℕ} (hd : 0 < d) (h : a ∣ (d:ℤ)*b) :
    a.natAbs ≤ d * Int.gcd a b := by
  by_cases ha : a = 0
  · simp [ha]
  have hh : a.natAbs ∣ d * b.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
  change _ ≤ d * Nat.gcd a.natAbs b.natAbs
  rw [← Nat.gcd_mul_left]
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hd (Int.natAbs_pos.mpr ha)))
    (Nat.dvd_gcd (dvd_mul_left _ _) hh)

def adjugateSum {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R) (z : ι → R) : R := ∑ i, (M.adjugate *ᵥ z) i

theorem adjugateSum_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} {x z : ι → ℤ} {d : ℕ} (h : M *ᵥ x = d • z) :
    M.det ∣ (d:ℤ) * adjugateSum M z := by
  have he := congrArg M.adjugate.mulVec h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at he
  rw [adjugateSum,Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  exact ⟨x i,by simpa [nsmul_eq_mul] using (congrFun he i).symm⟩

theorem sylvester_gcd_bound {B : Matrix (Fin k) (Fin k) ℤ} {C : Matrix (Fin l) (Fin l) ℤ}
    {X Z : Matrix (Fin k) (Fin l) ℤ} {d : ℕ} (hd : 0 < d)
    (h : X * C - B * X = d • Z) :
    let M := sylvesterMatrix B C
    M.det.natAbs ≤ d * Int.gcd M.det (adjugateSum M (vec Z)) := by
  exact gcd_order_bound hd (adjugateSum_dvd (x := vec X) (by rw [sylvesterMatrix_apply,h,vec_smul]))

end Matrices
