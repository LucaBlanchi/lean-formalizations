module

public import Matrices.PrescribedStandardBlock

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Module Matrix
noncomputable section

theorem standardRoot_aeval {p : ℚ[X]} [Fact (Irreducible p)] (hm : p.Monic) (a : ℕ)
    (q : ℚ[X]) (x : Fin (p.natDegree*a) → ℚ) :
    rationalCoords (rootIndices hm a) (aeval (standardRoot hm a) q *ᵥ x) =
      aeval (AdjoinRoot.root p) q • rationalCoords (rootIndices hm a) x := by
  induction q using Polynomial.induction_on generalizing x with
  | C c =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec,map_smul,algebraMap_smul]
  | add q r hq hr =>
    rw [map_add,map_add (aeval (AdjoinRoot.root p)),Matrix.add_mulVec,map_add,hq,hr,add_smul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval (AdjoinRoot.root p)),aeval_X,aeval_X,
      ← Matrix.mulVec_mulVec,ih,standardRoot_apply,mul_smul]

theorem standardRoot_zero {p : ℚ[X]} [Fact (Irreducible p)] (hm : p.Monic) (a : ℕ) :
    aeval (standardRoot hm a) p = 0 := by
  apply Matrix.mulVec_injective
  funext x
  apply (rationalCoords (rootIndices hm a)).injective
  erw [standardRoot_aeval,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,zero_smul,Matrix.zero_mulVec,map_zero]

theorem Factors.standardBlock_zero {n r : ℕ} (F : Factors n r) (w : Columns n r)
    (s : Fin (countActive w)) :
    aeval (F.standardBlock w s) (F.p (primary w s)) = 0 := by
  let : Fact (Irreducible (F.p (primary w s))) := ⟨F.irred _⟩
  exact standardRoot_zero (F.monic _) _

end
end Matrices.Prescribed
