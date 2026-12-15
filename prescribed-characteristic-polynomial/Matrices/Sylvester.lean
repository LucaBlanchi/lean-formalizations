module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Tactic.Abel

@[expose] public section


/-! Coprime diagonal blocks in §3. -/
namespace Matrices

open Polynomial

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- A rectangular intertwiner also intertwines polynomial evaluations. -/
theorem intertwine_aeval {B : Matrix ι ι K} {C : Matrix κ κ K} {X : Matrix ι κ K}
    (h : X * C = B * X) (p : K[X]) :
    X * aeval C p = aeval B p * X := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c =>
    have hn : X * C ^ n = B ^ n * X := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_succ]
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, hn]

/-- The Sylvester operator on the off-diagonal block. -/
def sylvester (B : Matrix ι ι K) (C : Matrix κ κ K) :
    Matrix ι κ K →ₗ[K] Matrix ι κ K where
  toFun X := X * C - B * X
  map_add' X Y := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c X := by simp [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem sylvester_injective {B : Matrix ι ι K} {C : Matrix κ κ K}
    (h : IsCoprime B.charpoly C.charpoly) : Function.Injective (sylvester B C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  have he : X * C = B * X := sub_eq_zero.mp hx
  obtain ⟨p, q, hpq⟩ := h
  have hB := congrArg (aeval B) hpq
  rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at hB
  have hC := intertwine_aeval he C.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.mul_zero] at hC
  calc
    X = (1 : Matrix ι ι K) * X := (Matrix.one_mul X).symm
    _ = 0 := by rw [← hB, Matrix.mul_assoc, ← hC, Matrix.mul_zero]

theorem sylvester_bijective {B : Matrix ι ι K} {C : Matrix κ κ K}
    (h : IsCoprime B.charpoly C.charpoly) : Function.Bijective (sylvester B C) :=
  ⟨sylvester_injective h, LinearMap.injective_iff_surjective.mp (sylvester_injective h)⟩

end Matrices
