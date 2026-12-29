module
public import Proofs.Hierarchy.DetectCount
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Matrix Module

def markedBit (n : ℕ) : Bits n := Fin.cons 1 (fun _ => 0)

omit [Fintype K] in
theorem tail_matrix (C : Mat n) (a : K) :
    (testMatrix C (markedBit n) a).submatrix id Fin.succ = pencil 1 C a := by
  ext i j
  simp [testMatrix,commPart,squarePart,markedBit,pencil,Matrix.one_apply]

omit [Fintype K] in
theorem full_rank (C : Mat n) (hb : n < (minpoly F b).natDegree) :
    (testMatrix C (markedBit n) b).rank = n := by
  have hh : (pencil 1 C b).det ≠ 0 := by
    rw [Ne,det_test _ _ b (by simpa)]
    have eq : ((Polynomial.X : Polynomial F) • (1 : Mat n).map Polynomial.C +
        C.map Polynomial.C : Matrix _ _ (Polynomial F)) = (-C).charmatrix := by
      ext i j
      simp [charmatrix_apply,diagonal_apply,Matrix.one_apply]
      split <;> simp [sub_eq_add_neg,CharTwo.neg_eq]
    rw [eq]
    exact (Matrix.charpoly_monic (-C)).ne_zero
  have h := rank_submatrix_le (testMatrix C (markedBit n) b) id Fin.succ
  rw [tail_matrix,rank_of_det_ne_zero hh,Fintype.card_fin] at h
  exact le_antisymm (by simpa using (testMatrix C (markedBit n) b).rank_le_card_height) h

omit [Fintype K] in
theorem drops (C : Mat n) (v : Fin n → K) (hv : v ≠ 0)
    (e : ∀ j, (∑ i, (C i j) • v i) = a * v j) :
    (testMatrix C (markedBit n) a).rank < n := by
  let M := testMatrix C (markedBit n) a
  have hz : ∑ i, v i • M.row i = 0 := by
    funext j
    rw [Finset.sum_apply]
    induction j using Fin.cases with
    | zero => simp [M,Matrix.row,testMatrix,commPart,squarePart,markedBit,pencil]
    | succ j =>
      have he (i : Fin n) : M.row i j.succ =
          (if i = j then a else 0) + algebraMap F K (C i j) := by
        change (M.submatrix id Fin.succ) i j = _
        rw [show M.submatrix id Fin.succ = pencil 1 C a from tail_matrix C a]
        simp [pencil,Matrix.one_apply]
      simp only [Pi.smul_apply,he,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply]
      have h := e j
      simp only [Algebra.smul_def] at h
      simp_rw [mul_comm (v _) (algebraMap F K _)]
      rw [h,mul_comm (v j),CharTwo.add_self_eq_zero]
  by_contra! h
  have he : M.rank = n :=
    le_antisymm (by simpa using M.rank_le_card_height) h
  have hi : LinearIndependent K M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_row,he,Fintype.card_fin]
  exact hv (funext (Fintype.linearIndependent_iff.mp hi v hz))

end TwoProfiles
