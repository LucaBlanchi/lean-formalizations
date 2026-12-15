module

public import Matrices.Sylvester
public import Matrices.CyclicVector
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.Data.Matrix.Block

@[expose] public section


/-! The cyclic primary case: splitting, the Sylvester cokernel, and its orbit (§4). -/
namespace Matrices
open Matrix Polynomial

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]} {m : ℕ}

theorem aeval_block_diagonal (B : Matrix ι ι K) (C : Matrix κ κ K) (p : K[X]) :
    aeval (fromBlocks B 0 0 C) p = fromBlocks (aeval B p) 0 0 (aeval C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, fromBlocks_add, add_zero]
  | monomial n c =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one,
      fromBlocks_diagonal_pow, fromBlocks_smul]

theorem aeval_zero_of_sylvester_range (hz : Z ∈ LinearMap.range (sylvester B C))
    (hB : aeval B f = 0) (hC : aeval C f = 0) :
    aeval (fromBlocks B Z 0 C) f = 0 := by
  obtain ⟨X,hX⟩ := hz
  change X * C - B * X = Z at hX
  let U := fromBlocks (1 : Matrix ι ι K) X 0 (1 : Matrix κ κ K)
  have he : U * fromBlocks B 0 0 C = fromBlocks B Z 0 C * U := by
    simp [U, fromBlocks_multiply, ← hX, add_sub_cancel]
  have hi : U * fromBlocks 1 (-X) 0 1 = 1 := by simp [U, fromBlocks_multiply]
  have hp := intertwine_aeval he f
  rw [aeval_block_diagonal, hB, hC, fromBlocks_zero, Matrix.mul_zero] at hp
  rw [← Matrix.mul_one (aeval _ _), ← hi, ← Matrix.mul_assoc, ← hp, Matrix.zero_mul]

theorem primary_sylvester_not_mem (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    Z ∉ LinearMap.range (sylvester B C) := by
  intro hz
  have he := aeval_zero_of_sylvester_range (f := f ^ (m+1)) hz
    (by rw [map_pow, ← hB, Matrix.aeval_self_charpoly, zero_pow (Nat.succ_ne_zero _)])
    (by rw [← hC, Matrix.aeval_self_charpoly])
  have hd := minpoly.dvd K _ he
  rw [hA, pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at hd
  omega

variable (B C)

def sylvesterAction : Module.End K (Matrix ι κ K ⧸ LinearMap.range (sylvester B C)) :=
  let L : Module.End K (Matrix ι κ K) :=
    { toFun := fun Y => B * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let P := LinearMap.range (sylvester B C)
  P.mapQ P L (by
    rintro _ ⟨X,rfl⟩
    refine ⟨B * X, ?_⟩
    change B * X * C - B * (B * X) = B * (X * C - B * X)
    rw [Matrix.mul_sub, Matrix.mul_assoc])

omit [DecidableEq κ] in
theorem sylvesterAction_pow (Z : Matrix ι κ K) (r : ℕ) :
    (sylvesterAction B C ^ r) ((LinearMap.range (sylvester B C)).mkQ Z) =
      (LinearMap.range (sylvester B C)).mkQ (B ^ r * Z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Matrix.mul_assoc]
    rfl

omit [DecidableEq κ] in
theorem sylvesterAction_aeval (Z : Matrix ι κ K) (p : K[X]) :
    aeval (sylvesterAction B C) p ((LinearMap.range (sylvester B C)).mkQ Z) =
      (LinearMap.range (sylvester B C)).mkQ (aeval B p * Z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, Matrix.add_mul]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, sylvesterAction_pow, Matrix.smul_mul,
      Matrix.one_mul, map_smul]

variable {B C}

theorem primary_sylvester_orbit (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    LinearIndependent K (fun i : Fin f.natDegree =>
      (LinearMap.range (sylvester B C)).mkQ (B ^ i.val * Z)) := by
  let q := (LinearMap.range (sylvester B C)).mkQ
  have hx : q Z ≠ 0 := by
    exact fun h => primary_sylvester_not_mem hf hB hC hA ((Submodule.Quotient.mk_eq_zero _).mp h)
  have he : (aeval (sylvesterAction B C) f ^ 1) (q Z) = 0 := by
    rw [pow_one, show q = (LinearMap.range (sylvester B C)).mkQ from rfl, sylvesterAction_aeval, ← hB, Matrix.aeval_self_charpoly,
      Matrix.zero_mul, map_zero]
  have h := primary_orbit_linearIndependent hf he (by simpa using hx)
  rw [Nat.one_mul] at h
  simpa only [q, sylvesterAction_pow] using h

end Matrices
