module
public import Proofs.Diagonal
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


theorem prod_error {k b d : ℕ → ℝ} (a : ∀ i ∈ P, 0 ≤ b i)
    (e : ∀ i ∈ P, |k i - b i| ≤ d i) :
    |(∏ i ∈ P, k i) - ∏ i ∈ P, b i| + ∏ i ∈ P, b i ≤ ∏ i ∈ P, (d i + b i) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have ae := fun i r => a i (mem_insert_of_mem r)
    have ee := fun i r => e i (mem_insert_of_mem r)
    have v := e p (mem_insert_self _ _)
    have q := a p (mem_insert_self _ _)
    have n := (abs_nonneg _).trans v
    have m := prod_nonneg ae
    have u := ih ae ee
    have w : |∏ i ∈ P, k i| ≤ ∏ i ∈ P, (d i + b i) :=
      by
        have l := abs_sub_abs_le_abs_sub (∏ i ∈ P, k i) (∏ i ∈ P, b i)
        rw [abs_of_nonneg m] at l; linarith
    rw [prod_insert h,prod_insert h,prod_insert h,
      show k p * (∏ i ∈ P, k i) - b p * (∏ i ∈ P, b i) =
        (k p-b p) * (∏ i ∈ P, k i) + b p * ((∏ i ∈ P, k i) - ∏ i ∈ P, b i) by ring]
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_mul,abs_mul,abs_of_nonneg q,add_mul,add_assoc,← mul_add]
    exact add_le_add (mul_le_mul v w (abs_nonneg _) n) (mul_le_mul_of_nonneg_left u q)

variable [DecidableEq T]
def loss (p : ℕ) := 8 / (p:ℝ)^2

theorem overcount (h : PrimeSet P) :
    ∑ z ∈ tuples T P R, ∏ p ∈ P, (loss p + base p z) ≤
      (∏ p ∈ P, (1 + loss p * 4^Fintype.card T)) * height P R ^ Fintype.card T := by
  simp only [prod_add loss]
  rw [sum_comm]
  have eq : ∏ p ∈ P, (1 + loss p * 4^Fintype.card T) =
      ∑ U ∈ P.powerset, ∏ p ∈ U, (loss p * 4^Fintype.card T) := prod_one_add P
  rw [eq]
  rw [sum_mul]
  refine sum_le_sum fun U _ => ?_
  rw [← mul_sum,tensor,prod_mul_distrib,prod_const,mul_assoc]
  have n : 0 ≤ ∏ p ∈ U, loss p := prod_nonneg (fun _ _ => by unfold loss; positivity)
  apply mul_le_mul_of_nonneg_left _ n
  have t := pow_le_pow_left₀ (sum_nonneg fun d (_ : d ∈ pairs P R) => ref_nonneg h U d)
    (reference_off h R U) (Fintype.card T)
  rwa [mul_pow,mul_comm (height _ _ ^ _),← pow_mul,Nat.mul_comm,pow_mul] at t

theorem global_error (h : PrimeSet P) (k : ℕ → (T → Two) → ℝ)
    (e : ∀ p ∈ P, ∀ z, |k p z - base p z| ≤ loss p) :
    |(∑ z ∈ tuples T P R, ∏ p ∈ P, k p z) - height P R ^ Fintype.card T| ≤
      ((∏ p ∈ P, (1 + loss p * 4^Fintype.card T))-1) * height P R ^ Fintype.card T := by
  have t := tensor (T:=T) P ∅ R
  rw [sdiff_empty,reference] at t
  rw [sub_mul,one_mul,le_sub_iff_add_le,← t,← sum_sub_distrib]
  apply le_trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
  rw [← sum_add_distrib]
  conv_rhs => rw [t]
  refine le_trans (sum_le_sum ?_) (overcount h)
  intro z _
  exact prod_error (fun p u => prod_nonneg (fun _ _ => same_nn (h _ u) _ _)) (fun p u => e p u z)
end SimplexRemoval.Sieve
