module

public import Proofs.Cost.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolating between consecutive explicit double-exponential cutoffs. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Filter

def log3 (x : ℝ) := Real.logb 2 (Real.logb 2 (Real.logb 2 x))

lemma log3_order {x y : ℝ} (p : 2 < x) (h : x ≤ y) : log3 x ≤ log3 y := by
  have two : (1:ℝ) < 2 := by norm_num
  have a := Real.logb_le_logb_of_le two (by linarith : 0 < x) h
  have b : 1 < Real.logb 2 x := by
    simpa [Real.logb_self_eq_one] using Real.logb_lt_logb two (by norm_num : (0:ℝ) < 2) p
  have c := Real.logb_le_logb_of_le two (by linarith : 0 < Real.logb 2 x) a
  exact Real.logb_le_logb_of_le two (Real.logb_pos two b) c

lemma log3_cap (K B : ℕ) :
    log3 (cap K B) = (K*B:ℕ) * lg (K*B) := by
  have l (i : ℕ) : Real.logb 2 ((2:ℝ)^i) = i := by
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  rw [log3,cap,show Real.logb 2 (tower _) = _ from tower_lg _,l]
  exact lg_pow _ _

lemma rate_window {K B : ℕ} (p : 0 < K) (q : 2 ≤ B) {x : ℝ}
    (l : (cap K B : ℝ) ≤ x) (h : x < cap K (B+1)) :
    0 < log3 x ∧ log3 x / Real.logb 2 (log3 x) ≤ 4*K*B := by
  have a : 2 ≤ K*B := q.trans (Nat.le_mul_of_pos_left B p)
  have b : K*(B+1) ≤ (K*B)^2 := by
    rw [sq]
    exact (by rw [Nat.mul_add,Nat.mul_one];have := Nat.le_mul_of_pos_right K (by omega : 0 < B)
              omega : K*(B+1) ≤ 2*(K*B)).trans (Nat.mul_le_mul_right _ a)
  have c : 2 < cap K B :=
    tower_strict (show 0 < (K*B)^(K*B) from Nat.pow_pos (by omega))
  have lc : (2:ℝ) < cap K B := by exact_mod_cast c
  have lo := log3_order lc l
  have hi := log3_order (lc.trans_le l) h.le
  rw [log3_cap] at lo hi
  have lg₂ : 1 ≤ lg (K*B) := lg_two.symm.le.trans (lg_mono (by decide) a)
  have mm : (2:ℝ) ≤ (↑(K*B:ℕ):ℝ) := by exact_mod_cast a
  have mx : (↑(K*B:ℕ):ℝ) ≤ log3 x := (le_mul_of_one_le_right (by linarith) lg₂).trans lo
  have l4 : lg (K*B) ≤ Real.logb 2 (log3 x) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) mx
  have p4 : 0 < Real.logb 2 (log3 x) := by linarith
  have ll := lg_mono (show 0 < K*(B+1) by positivity) b
  rw [lg_pow,Nat.cast_ofNat] at ll
  have ub : (↑(K*(B+1):ℕ):ℝ) ≤ 2*(↑(K*B:ℕ):ℝ) := by
    exact_mod_cast (show K*(B+1) ≤ 2*(K*B) by
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.le_mul_of_pos_right K (by omega : 0 < B)
      omega)
  refine ⟨by linarith, (div_le_iff₀ p4).mpr ?_⟩
  refine hi.trans ((mul_le_mul ub (ll.trans (mul_le_mul_of_nonneg_left l4 (by norm_num)))
    (lg_nonneg (by positivity)) (by positivity)).trans_eq ?_)
  push_cast
  ring

lemma next_cap {K N : ℕ} (hK : 0 < K) (hN : 2 ≤ N) (x : ℝ)
    (hx : (cap K N : ℝ) ≤ x) :
    ∃ B ≥ N, (cap K B : ℝ) ≤ x ∧ x < cap K (B+1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have high : ∃ j, N ≤ j ∧ x < cap K (j+1) := by
    let j := N+m
    have e : m ≤ cap K (j+1) :=
      (show m ≤ j+1 by unfold j;omega).trans ((Nat.le_mul_of_pos_left _ hK).trans
        ((Nat.le_self_pow (by positivity : K*(j+1) ≠ 0) _).trans (tower_strict.id_le _)))
    exact ⟨j,Nat.le_add_right _ _,hm.trans_le (by exact_mod_cast e)⟩
  have g := Nat.find_spec high
  refine ⟨_,g.1,?_,g.2⟩
  rcases g.1.eq_or_lt with l|l
  · rwa [←l]
  by_contra! e
  exact Nat.find_min high (show Nat.find high-1 < Nat.find high by omega)
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩

end AMC.Cost
