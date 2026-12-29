module

public import Proofs.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The free-table example separates the two quantum models. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [Fintype A] {d n : ℕ}

omit [Fintype A] in
theorem Form.free_nonconstant {V : Type} [AddCommGroup V] [Fintype V] {m : ℕ}
    [NeZero m] (L : Form V) (e : Tables m × V ↪ A) : nonconstant (L.freeFn e) := by
  let i : Blocks m := (true,0)
  let b : Mask (Blocks m) V := fun j _ => if j=i then 1 else 0
  refine ⟨L.freeInput e 0 0,L.freeInput e 0 b,?_⟩
  rw [L.free_restricted,L.free_restricted,toggle_dot,toggle_dot]
  simp [b]

theorem overhead_block (hd : 2 ≤ d) :
    logb 2 (1/probability (Blocks (d^2)) (Cube (Fin d))) ≤ 8*d := by
  refine le_trans (logb_le_logb_of_le (by norm_num) ?_ ?_) (overhead hd)
  · unfold probability
    rw [Fintype.card_prod,block_card]
    positivity
  rw [probability,probability,one_div_one_div,one_div_one_div,Fintype.card_prod,
    block_card,Fintype.card_prod (α:=Tables _),table_card]
  gcongr;omega

theorem small_schur {q : ℕ} (hd : 2 ≤ d) (hq : q ≤ d^3) :
    logb 2 (1+(q:ℝ)) ≤ 1+3*logb 2 d := by
  have he : 1 ≤ d^3 := one_le_pow₀ (by omega)
  have hl := upper_logs he
  rw [Nat.cast_pow,logb_pow] at hl
  push_cast at hl
  rw [add_comm]
  exact (logb_le_logb_of_le (by norm_num) (by positivity) (add_le_add_left
    (by exact_mod_cast hq : (q:ℝ) ≤ (d:ℝ)^3) _)).trans hl

theorem free_lower (hd : 2 ≤ d) (e : Tables (d^2) × Cube (Fin d) ↪ A) :
    (d:ℝ)^2 * (d-2-6*logb 2 d) ≤ cost (parallel A) ((dots (Fin d)).freeFn e) := by
  refine lower_cost (parallel_admits _) ?_
  intro q b hb
  by_cases hq : q ≤ d^3
  · have h := (dots (Fin d)).batch_bias e hb
    rw [schur,Fintype.card_fun,block_card,vector_card] at h
    push_cast at h
    have pos := hb.1
    have hu := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
    rw [logb_mul (by positivity) pos.ne',logb_pow,log_two_pow,logb_pow,
      logb_mul (by positivity) (by positivity),log_root (by positivity),log_two_pow] at hu
    push_cast at hu
    unfold budget
    rw [one_div,logb_inv]
    linarith only [hu,mul_le_mul_of_nonneg_left (small_schur hd hq) (sq_nonneg (d:ℝ)),Nat.cast_nonneg (α:=ℝ) q]
  have hl : (d:ℝ)^3 ≤ q := by exact_mod_cast (not_le.mp hq).le
  have hg := logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d)
  unfold budget
  linarith only [hl,hb.penalty,sq_nonneg (d:ℝ),mul_nonneg (sq_nonneg (d:ℝ)) hg]

omit [Fintype A] in
theorem free_upper (hd : 2 ≤ d) (e : Tables (d^2) × Cube (Fin d) ↪ A) :
    cost (adaptive A) ((dots (Fin d)).freeFn e) ≤ 2*(d:ℝ)^2+9*d := by
  have : NeZero d := ⟨by omega⟩
  refine ((dots (Fin d)).free_feasible e (by nlinarith)).upper.trans ?_
  have hp := probability_range (I:=Blocks (d^2)) (V:=Cube (Fin d))
  unfold budget
  rw [show ∀ x y : ℝ, 1/(x*(1/y)) = 1/x*y from fun x y => by
    rw [← div_eq_mul_one_div,div_div_eq_mul_div];ring]
  rw [logb_mul (one_div_ne_zero hp.1.ne') (by positivity),log_root (by positivity),
    vector_card,Nat.cast_pow,Nat.cast_ofNat,log_two_pow]
  push_cast
  linarith [overhead_block hd,Nat.cast_nonneg (α:=ℝ) d]

end WeakQueries
