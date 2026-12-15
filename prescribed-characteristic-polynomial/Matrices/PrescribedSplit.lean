module

public import Matrices.PrimarySylvester
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Matrices.Prescribed

open Matrix Polynomial Module

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]}

/-- The divided difference on an intertwining block is the ordinary derivative. -/
theorem aeval_intertwiner (hz : Z * C = B * Z) (p : K[X]) :
    aeval (fromBlocks B Z 0 C) p =
      fromBlocks (aeval B p) (aeval B (derivative p) * Z) 0 (aeval C p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one]
    simpa using (fromBlocks_smul a (1 : Matrix ι ι K) 0 0 (1 : Matrix κ κ K))
  | add p q hp hq =>
    simp only [map_add,hp,hq,fromBlocks_add,add_zero,Matrix.add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,ih,aeval_X,fromBlocks_multiply,
      derivative_mul (g := X),derivative_X,mul_one]
    simp only [map_add,map_mul,aeval_X]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.add_mul,
      Matrix.mul_assoc,hz]
    rw [add_comm]

theorem sylvester_complement (hf : f.Separable)
    (hB : aeval B f = 0) (hC : aeval C f = 0) :
    IsCompl (LinearMap.range (sylvester B C)) (LinearMap.ker (sylvester B C)) := by
  have hd : Disjoint (LinearMap.range (sylvester B C)) (LinearMap.ker (sylvester B C)) := by
    refine Submodule.disjoint_def.mpr ?_
    intro Y hy hz
    have hu := aeval_zero_of_sylvester_range hy hB hC
    rw [aeval_intertwiner (sub_eq_zero.mp hz),hB,hC] at hu
    have hv : aeval B (derivative f) * Y = 0 := by
      exact congrArg Matrix.toBlocks₁₂ hu
    obtain ⟨p,q,hpq⟩ := hf
    have he := congrArg (aeval B) hpq
    rw [map_add,map_mul,hB,mul_zero,zero_add,map_mul,map_one] at he
    rw [← Matrix.one_mul Y,← he,Matrix.mul_assoc,hv,Matrix.mul_zero]
  refine ⟨hd,codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (sylvester B C))
    (LinearMap.ker (sylvester B C))
  rw [hd.eq_bot,finrank_bot,add_zero] at he
  exact he.trans (sylvester B C).finrank_range_add_finrank_ker

end Matrices.Prescribed
