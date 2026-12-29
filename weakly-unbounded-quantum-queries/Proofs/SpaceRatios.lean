module

public import Proofs.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any model between pure query-register algorithms and D-dimensional
algorithms attains the same constant if log D ~ log n. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [Fintype A] {q D n d : ℕ} {P : Model A} {b : ℝ} {f : Cube A → Bit}

theorem register_dimension (hD : 2*Fintype.card A ≤ D) : pureRegister A ≤ dimension D A := by
  intro t p h
  obtain ⟨W,inst,u,M,hw,hu,hm,rfl⟩ := h
  have hh : Run A W t u := by
    induction hu with
    | start v hv => exact .start v hv
    | free _ U ih => exact ih.free U
    | query _ p _ ih => exact ih.query p
  exact Mix.pure ⟨W,inst,u,M,hw.trans hD,hh,hm,rfl⟩

omit [Fintype A] in
theorem dimension_relax : dimension D A ≤ adaptive A := by
  intro t p h
  apply Mix.map h
  rintro _ ⟨W,inst,u,M,_,hu,_,rfl⟩
  exact Mix.pure ⟨W,inst,u,_,hu,hu.free M,rfl⟩

omit [Fintype A] in
theorem feasible.incl {R : Model A} (h : feasible P f q b) (e : P ≤ R) :
    feasible R f q b := by
  obtain ⟨h,hh,p,hp,hx⟩ := h
  exact ⟨h,hh,p,e _ _ hp,hx⟩

omit [Fintype A] in
theorem admitted_pos (e : P ≤ dimension D A) (hf : nonconstant f) (h : admits P f) :
    1 ≤ cost P f := by
  refine lower_cost h ?_
  intro q b hb
  have hn := nonzero hf ((hb.incl e).incl dimension_relax)
  exact le_add_of_le_of_nonneg (by exact_mod_cast hn) hb.penalty

omit [Fintype A] in
theorem restricted_bound (e : P ≤ dimension D A) (hd : 1 ≤ D)
    (hf : nonconstant f) (h : admits P f) :
    cost (parallel A) f ≤ (1+logb 2 D/2)*cost P f := by
  have hc := logb_nonneg (by norm_num : (1:ℝ)<2) (by exact_mod_cast hd : (1:ℝ) ≤ D)
  rw [mul_comm,← div_le_iff₀ (by linarith : 0 < 1+logb 2 D/2)]
  apply lower_cost h
  intro q b hb
  rw [div_le_iff₀ (by linarith)]
  have he := hb.incl e
  have hn := nonzero hf (he.incl dimension_relax)
  cases q with
  | zero => omega
  | succ q =>
    let t := Real.sqrt D^q
    have ht : 1 ≤ t := one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hd))
    have pos : 0 < t := by linarith
    have haz : feasible (parallel A) f (q+1) (b/t) := by
      obtain ⟨h,hh,p,hp,hx⟩ := he
      refine ⟨div_pos h pos,(div_le_self h.le ht).trans hh,_,space_transfer hp,?_⟩
      intro x
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hx x) pos.le
    refine haz.upper.trans ?_
    unfold budget
    rw [show 1/(b/t) = 1/b * t by rw [div_div_eq_mul_div];ring,
      logb_mul (one_div_ne_zero hb.1.ne') pos.ne']
    unfold t
    rw [logb_pow,log_root (by positivity)]
    push_cast
    nlinarith only [hb.penalty,hc]

theorem padded_interpolate (hn : padded 5 ≤ n) :
    ∃ d : ℕ, 5 ≤ d ∧ padded d ≤ n ∧ logb 2 n ≤ d+8+3*logb 2 (logb 2 n) := by
  let d := Nat.findGreatest (fun j => padded j ≤ n) n
  have le : 5 ≤ n := (by decide : 5 ≤ padded 5).trans hn
  have hd : 5 ≤ d := Nat.le_findGreatest le hn
  have hb : padded d ≤ n := Nat.findGreatest_spec (P:=fun j => padded j ≤ n) le hn
  have he : 2^d ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d^3)).trans hb
  have lt : d < n := Nat.lt_two_pow_self.trans_le he
  have hh : n < padded (d+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=fun j => padded j ≤ n) (Nat.lt_succ_self d) lt)
  have hc : (d:ℝ) ≤ logb 2 n := (log_two_pow d).ge.trans
    (logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast he))
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have t := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ) < d+1 by positivity)
    (show (d:ℝ)+1 ≤ 2*logb 2 n by linarith)
  rw [logb_mul (by norm_num) (by linarith),log_two] at t
  have hu := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (n:ℝ)) (by exact_mod_cast hh.le : (n:ℝ) ≤ padded (d+1))
  have lg : logb 2 16 = 4 := by
    simpa only [show (2:ℝ)^4=16 by norm_num,Nat.cast_ofNat] using log_two_pow 4
  unfold padded at hu
  push_cast at hu
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    lg,logb_pow,log_two_pow] at hu
  push_cast at hu
  exact ⟨d,hd,hb,by linarith⟩

end WeakQueries
