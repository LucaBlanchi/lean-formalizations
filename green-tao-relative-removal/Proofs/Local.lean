module
public import Proofs.Center
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


theorem prod_two_le {f : T → ℝ} (a : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1) {i j : T}
    (h : i ≠ j) : ∏ k, f k ≤ f i * f j := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (a j)
    (prod_le_one₀ (fun k _ => a k) (fun k _ => b k))) (a i)

theorem abs_expect {Y : Type} [Fintype Y] (f : Y → ℝ) :
    |𝔼 y, f y| ≤ 𝔼 y, |f y| := by
  rw [abs_le,← expect_neg_distrib]
  exact ⟨expect_le_expect (fun _ _ => neg_abs_le _),expect_le_expect (fun _ _ => le_abs_self _)⟩

variable [Fact p.Prime] {Y : Type} [Fintype Y] [Nonempty Y]

def localAvg (g : T → Y → ZMod p) (z : T → Two) :=
  𝔼 y, ∏ i, term p (z i) (g i y)

theorem basic (z : Two) (a : active p z) : same p z.1 z.2 ≤ 2/(p:ℝ) := by
  rw [← local_mean (p:=p),← abs_mean]
  exact expect_le_expect fun x _ => (le_abs_self _).trans (term_better Fact.out a x)

theorem local_error (g : T → Y → ZMod p)
    (s : ∀ i (f : ZMod p → ℝ), 𝔼 y, f (g i y) = 𝔼 x, f x)
    (d : ∀ i j, i ≠ j → ∀ f : ZMod p × ZMod p → ℝ,
      𝔼 y, f (g i y,g j y) = 𝔼 x, f x) (z : T → Two) :
    |localAvg g z - base p z| ≤ loss p := by
  classical
  have hp : p.Prime := Fact.out
  have e (i : T) (n : ¬active p (z i)) (y : Y) := inactive (A:=(z i).1) (B:=(z i).2) n (g i y)
  have f (i : T) (n : ¬active p (z i)) := (inactive (A:=(z i).1) (B:=(z i).2) n 0).2
  have nn : 0 ≤ loss p := by unfold loss; positivity
  by_cases a : ∃ i, active p (z i)
  · obtain ⟨i,hi⟩ := a
    by_cases b : ∃ j, j ≠ i ∧ active p (z j)
    · obtain ⟨j,hj,b⟩ := b
      have t : |localAvg g z| ≤ (2/(p:ℝ)) * (2/p) := by
        apply le_trans (abs_expect _)
        let v (x : ZMod p × ZMod p) := |center x.1| * |center x.2|
        have u : 𝔼 y, v (g i y,g j y) = (2/(p:ℝ)) * (2/p) := by
          rw [d _ _ hj.symm,Box.pair_mean]
          simp only [v,← mul_expect,← expect_mul,abs_mean]
        rw [← u]
        refine expect_le_expect fun y _ => ?_
        rw [abs_prod]
        exact (prod_two_le (fun _ => abs_nonneg _) (fun _ => term_bound hp _ _) hj.symm).trans
          (mul_le_mul (term_better hp hi _) (term_better hp b _) (abs_nonneg _) (abs_nonneg _))
      have c (k : T) : same p (z k).1 (z k).2 ≤ 1 := by
        unfold same; split_ifs <;> first | exact var_small hp | norm_num
      have n (k : T) : 0 ≤ same p (z k).1 (z k).2 := same_nn hp _ _
      have u : |base p z| ≤ 2/(p:ℝ) * (2/p) := by
        rw [base,abs_of_nonneg (prod_nonneg fun k _ => n k)]
        exact (prod_two_le n c hj.symm).trans
          (mul_le_mul (basic _ hi) (basic _ b) (n j) (by positivity))
      exact (abs_sub _ _).trans ((add_le_add t u).trans_eq (by unfold loss; ring))
    push Not at b
    have same' : base p z = same p (z i).1 (z i).2 :=
      prod_eq_single_of_mem i (mem_univ _) (fun j _ h => f j (b j h))
    have step (y : Y) : ∏ j, term p (z j) (g j y) = term p (z i) (g i y) :=
      prod_eq_single_of_mem i (mem_univ _) (fun j _ h => (e j (b j h) y).1)
    rw [localAvg,same']
    simp only [step,s i (term p (z i)),show 𝔼 x : ZMod p, term p (z i) x = same p (z i).1 (z i).2
      from local_mean _ _,sub_self,abs_zero]
    exact nn
  push Not at a
  have u (y : Y) : ∏ j, term p (z j) (g j y) = 1 := prod_eq_one fun j _ => (e _ (a _) y).1
  have k : base p z = 1 := prod_eq_one fun j _ => f _ (a j)
  simpa [localAvg,u,k] using nn

end SimplexRemoval.Sieve
