module

public import Proofs.BiasMomentBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {j : ℕ}

def walk (A : Mat ι) (i k : ι) (f : Fin j → ι) :=
  ∏ a : Fin (j+1), A (Fin.cons (α:=fun _ => ι) i f a) (Fin.snoc (α:=fun _ => ι) f k a)

omit [Fintype ι] [DecidableEq ι] in
theorem walk_step (A : Mat ι) (i k l : ι) (f : Fin j → ι) :
    walk A i k (Fin.cons (α:=fun _ => ι) l f) = A i l * walk A l k f := by
  simp only [walk,←Fin.cons_snoc_eq_snoc_cons]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem powers_walk (A : Mat ι) (j : ℕ) (i k : ι) :
    (A^(j+1)) i k = ∑ f : Fin j → ι, walk A i k f := by
  induction j generalizing i with
  | zero =>
    simp [walk,Fin.snoc]
  | succ j ih =>
    rw [pow_succ',Matrix.mul_apply,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ι)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    rw [ih,Finset.mul_sum]
    exact sum_congr rfl fun f _ => (walk_step A i k l f).symm

def edges [NeZero j] (A : Mat ι) (w : Fin j → ι) := ∏ x, A (w x) (w (x+1))

theorem succ_shift (i : Fin j) : i.castSucc+1 = i.succ := by
  simpa only [Fin.pred_succ] using Fin.castSucc_pred_add_one_eq i.succ_ne_zero

omit [Fintype ι] [DecidableEq ι] in
theorem closed_walk (A : Mat ι) (i : ι) (f : Fin j → ι) :
    edges A (Fin.cons (α:=fun _ => ι) i f) = walk A i i f := by
  refine prod_congr rfl fun x _ => ?_
  cases x using Fin.lastCases with
  | last => rw [Fin.last_add_one,Fin.cons_zero,Fin.snoc_last]
  | cast x => rw [succ_shift,Fin.cons_succ,Fin.snoc_castSucc]

theorem trace_words (A : Mat ι) (j : ℕ) [NeZero j] :
    trace (A^j) = ∑ w : Fin j → ι, edges A w := by
  cases j with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ j =>
    rw [trace,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ι)),Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,powers_walk]
    exact sum_congr rfl fun f _ => (closed_walk A i f).symm

omit [Fintype ι] [DecidableEq ι] in
theorem edges_scale [NeZero j] (z : ℂ) (A : Mat ι) (w : Fin j → ι) :
    edges (z • A) w = z^j*edges A w := by
  simp only [edges,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin]

theorem masked_words (A : Mat ι) (p : ℝ) (b : Bits ι) (j : ℕ) [NeZero j] :
    trace ((A*mask p b)^j) = ∑ w : Fin j → ι, edges A w * ∏ x, bit p (b (w x)) := by
  rw [rev_trace,trace_words]
  simp only [edges,mask,diagonal_mul,prod_mul_distrib]
  exact sum_congr rfl fun _ _ => mul_comm ..


end Bias

end ManovaMoments
