module
public import Proofs.Boundary
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N] {a : T → V → ℤ}

def offset (a : T → V → ℤ) (W b : ℕ) (x : V → ZMod N) (i : T) := W * (lin (a i) x).val + b

def actual (P : Finset ℕ) (z : T → Two) (u : T → ℕ) :=
  ∏ p ∈ P, ∏ i, term p (z i) (u i : ZMod p)

theorem actual_bd (h : PrimeSet P) (z : T → Two) (u : T → ℕ) :
    |actual P z u| ≤ 1 := by
  simp only [actual,abs_prod]
  exact prod_le_one₀ (fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
    (fun p hp => prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => term_bound (h p hp) _ _))

omit [DecidableEq V] in
theorem sim_bd (h : PrimeSet P) (z : T → Two) (u : T → ℕ) (x : Sample P V) :
    |simulated a W u z x| ≤ 1 := by
  simp only [simulated,abs_prod]
  exact prod_le_one₀ (fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
    (fun p _ => prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => term_bound (h _ p.property) _ _))

omit [Fintype T] [DecidableEq V] in
theorem cast_eq (x : V → ZMod N) {r : V → ℕ} {Q : ℕ} (u : ∀ i, r i ≤ Q) (W b) (i : T)
    (e : edge (width (a i) * Q) (lin (a i) x) ≠ 2) :
    (offset a W b (x + fun j => (r j : ZMod N)) i : ZMod p) =
      coef (a i) W (fun j => (r j : ZMod p)) + (offset a W b x i : ZMod p) := by
  have t := congrArg (fun z : ℤ => (z:ZMod p)) (nowrap _ x u e)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_sum,Int.cast_mul] at t
  unfold offset coef lin at *
  push_cast
  rw [t]
  ring

omit [DecidableEq V] in
theorem shift_diff (h : PrimeSet P) (z : T → Two) (W b : ℕ) (y : Sample P V)
    {r : V → ℕ} {Q : ℕ} (u : ∀ i, r i ≤ Q)
    (e : ∀ p : P, p.val ∈ support z → ∀ v, (r v : ZMod p.val) = y p v) (x : V → ZMod N) :
    |actual P z (offset a W b (x + fun j => (r j : ZMod N))) -
      simulated a W (offset a W b x) z y| ≤ boundary a Q x := by
  have t (i) := edge_nn (width (a i)*Q) (lin (a i) x)
  by_cases k : ∃ i, edge (width (a i)*Q) (lin (a i) x) = 2
  · obtain ⟨i,hi⟩ := k
    exact (abs_sub _ _).trans ((add_le_add (actual_bd h _ _) (sim_bd h _ _ _)).trans
      ((by norm_num : (1:ℝ)+1 ≤ 2).trans (hi.symm.trans_le
        (single_le_sum (fun j _ => t j) (mem_univ i)))))
  push Not at k
  suffices v : actual P z (offset a W b (x + fun j => (r j : ZMod N))) =
      simulated a W (offset a W b x) z y by
    rw [v,sub_self,abs_zero]
    exact sum_nonneg (fun i _ => t i)
  unfold actual simulated
  rw [← prod_attach P]
  refine prod_congr rfl fun p _ => prod_congr rfl fun i _ => ?_
  by_cases hi : active p.val (z i)
  · rw [cast_eq x u W b i (k i),show (fun j => (r j : ZMod p.val)) = y p from
      funext (e p (mem_support.mpr ⟨i,hi⟩))]
  exact (inactive hi _).1.trans (inactive hi _).1.symm

end SimplexRemoval.Sieve
