module
public import Proofs.Hierarchy.Detect
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Matrix
omit [Fintype K] in
theorem testMatrix_apply (C : Mat n) (t : Bits n) (x : Fin (n+1) → K) (a : K) (i : Fin n) :
    (testMatrix C t a).mulVec x i = bitSum C t x a i := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,testMatrix,pencil,commPart,
    squarePart,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,map_zero,add_zero,bitSum]
  have e (j : Fin n) :
      (a * algebraMap F K ((if i = j then t 0 else 0) + C i j * t j.succ) +
        algebraMap F K (C i j)) * x j.succ =
        (if i = j then t 0 • (a*x j.succ) else 0) +
          C i j • (x j.succ + t j.succ • (a*x j.succ)) := by
    split <;> simp only [map_add,map_mul,map_zero,Algebra.smul_def] <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rw [Algebra.smul_def (t i.succ)]
  ring

theorem test_iff (C : Mat n) (X : Fin (n+1) → Box a) :
    lift n (FreeGroup.lift X) (relators C) = 1 ↔
      (fun j => (X j).x) ∈ LinearMap.ker
        (testMatrix C (fun j => (X j).s) a).mulVecLin := by
  rw [LinearMap.mem_ker,funext_iff,funext_iff]
  apply forall_congr'
  intro i
  change FreeGroup.lift X (relators C i) = 1 ↔
    (testMatrix C (fun j => (X j).s) a).mulVec (fun j => (X j).x) i = 0
  rw [eval_relator,central_eq,testMatrix_apply]

end TwoProfiles
