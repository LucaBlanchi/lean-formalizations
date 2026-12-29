module

public import Proofs.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolating between consecutive input sizes. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real Filter Topology
open scoped Classical

variable {d n : ℕ}

theorem log_two : logb 2 2 = 1 := by simp

theorem upper_logs (hn : 1 ≤ n) : logb 2 ((n:ℝ)+1) ≤ 1 + logb 2 n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
  rwa [logb_mul (by norm_num) (by positivity),log_two] at h

theorem interpolate (hn : bits 5 ≤ n) :
    ∃ d : ℕ, 5 ≤ d ∧ bits d ≤ n ∧ logb 2 n ≤ d+5+2*logb 2 (logb 2 n) := by
  let d := Nat.findGreatest (fun j => bits j ≤ n) n
  have le : 5 ≤ n := (by decide : 5 ≤ bits 5).trans hn
  have hd : 5 ≤ d := Nat.le_findGreatest le hn
  have hb : bits d ≤ n := Nat.findGreatest_spec (P:=fun j => bits j ≤ n) le hn
  have he : 2^d ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*d^2)).trans hb
  have lt : d < n := Nat.lt_two_pow_self.trans_le he
  have hh : n < bits (d+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=fun j => bits j ≤ n) (Nat.lt_succ_self d) lt)
  have hc : (d:ℝ) ≤ logb 2 n := (log_two_pow d).ge.trans
    (logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast he))
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have t := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ) < d+1 by positivity)
    (show (d:ℝ)+1 ≤ 2*logb 2 n by linarith)
  rw [logb_mul (by norm_num) (by linarith),log_two] at t
  have hu := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (n:ℝ)) (by exact_mod_cast hh.le : (n:ℝ) ≤ bits (d+1))
  have lg : logb 2 4 = 2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num,Nat.cast_ofNat] using log_two_pow 2
  unfold bits at hu
  push_cast at hu
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    lg,logb_pow,log_two_pow] at hu
  push_cast at hu
  exact ⟨d,hd,hb,by linarith⟩

def spread (n : ℕ) := logb 2 n - 15 - 2*logb 2 (logb 2 n)

theorem joint (hn : bits 5 ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      spread n ≤ cost (classical (Fin n)) f / cost (adaptive (Fin n)) f ∧
      spread n / 2 ≤ cost (classical (Fin n)) f / cost (parallel (Fin n)) f := by
  obtain ⟨d,hd,hb,hl⟩ := interpolate hn
  obtain ⟨f,hf,hc,hq,hp⟩ := family (by omega) hb
  have he : (5:ℝ) ≤ d := by exact_mod_cast hd
  have low : spread n ≤ d-10 := by unfold spread;linarith
  have ha := positive_cost hf (P:=adaptive (Fin n)) (Or.inl rfl)
  have hpa := positive_cost hf (P:=parallel (Fin n)) (Or.inr rfl)
  refine ⟨f,hf,?_,?_⟩
  · rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_right (low.trans (by linarith : (d:ℝ)-10 ≤ d-5))
      (by linarith : 0 ≤ cost (adaptive (Fin n)) f)).trans ?_
    refine (mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ (d:ℝ)-5)).trans ?_
    nlinarith only [hc,sq_nonneg (d:ℝ),he]
  rw [le_div_iff₀ (by linarith)]
  refine (mul_le_mul_of_nonneg_right (by linarith : spread n/2 ≤ (d:ℝ)/2-2)
    (by linarith : 0 ≤ cost (parallel (Fin n)) f)).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ (d:ℝ)/2-2)).trans ?_
  nlinarith only [hc,sq_nonneg (d:ℝ),he]

theorem interval {P : ∀ A : Type, Model A} {l u : ℝ}
    (up : ∀ f : Cube (Fin n) → Bit, nonconstant f →
      cost (classical (Fin n)) f / cost (P (Fin n)) f ≤ u)
    (lo : ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      l ≤ cost (classical (Fin n)) f / cost (P (Fin n)) f) :
    l ≤ peak P n ∧ peak P n ≤ u := by
  obtain ⟨f,hf,he⟩ := lo
  let S := {z | ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
    z = cost (classical (Fin n)) f / cost (P (Fin n)) f}
  have hub : ∀ z ∈ S, z ≤ u := by
    rintro z ⟨g,hg,rfl⟩
    exact up g hg
  have hs : cost (classical (Fin n)) f / cost (P (Fin n)) f ∈ S := ⟨f,hf,rfl⟩
  exact ⟨he.trans (le_csSup ⟨u,hub⟩ hs),csSup_le ⟨_,hs⟩ hub⟩

theorem ratio_bounds (hn : bits 5 ≤ n) :
    (spread n ≤ peak adaptive n ∧ peak adaptive n ≤ logb 2 n + 4) ∧
    (spread n/2 ≤ peak parallel n ∧ peak parallel n ≤ (logb 2 n + 6)/2) := by
  obtain ⟨f,hf,hq,hp⟩ := joint hn
  have h := upper_logs ((by decide : 1 ≤ bits 5).trans hn)
  constructor
  · refine interval ?_ ⟨f,hf,hq⟩
    intro g hg
    have hu := adaptive_upper g
    rw [Fintype.card_fin] at hu
    have l := positive_cost hg (P:=adaptive (Fin n)) (Or.inl rfl)
    rw [div_le_iff₀ (by linarith)]
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  refine interval ?_ ⟨f,hf,hp⟩
  intro g hg
  have hu := parallel_upper g
  rw [Fintype.card_fin] at hu
  have l := positive_cost hg (P:=parallel (Fin n)) (Or.inr rfl)
  rw [div_le_iff₀ (by linarith)]
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem logn_top : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem normalized : Tendsto (fun n : ℕ => logb 2 n/logb 2 n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [logn_top.eventually (eventually_gt_atTop 0)] with n hn
  exact (div_self hn.ne').symm

theorem spread_limit : Tendsto (fun n : ℕ => spread n/logb 2 n) atTop (𝓝 1) := by
  have t := (tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp logn_top
  simp only [Function.comp_def,pow_one,one_mul,add_zero] at t
  simpa only [spread,sub_div,mul_div_assoc,mul_zero,sub_zero] using
    (normalized.sub (logn_top.const_div_atTop 15)).sub (t.const_mul 2)

theorem add_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (logb 2 n+x)/logb 2 n) atTop (𝓝 1) := by
  simpa only [add_div,add_zero] using normalized.add (logn_top.const_div_atTop x)

theorem ratio_limit :
    Tendsto (fun n : ℕ => peak adaptive n/logb 2 n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => peak parallel n/logb 2 n) atTop (𝓝 (1/2)) := by
  have large := logn_top.eventually (eventually_gt_atTop 0)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' spread_limit (add_limit 4)
    · filter_upwards [eventually_ge_atTop (bits 5),large] with n hn hx
      exact div_le_div_of_nonneg_right (ratio_bounds hn).1.1 hx.le
    filter_upwards [eventually_ge_atTop (bits 5),large] with n hn hx
    exact div_le_div_of_nonneg_right (ratio_bounds hn).1.2 hx.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (spread_limit.div_const 2)
    ((add_limit 6).div_const 2)
  · filter_upwards [eventually_ge_atTop (bits 5),large] with n hn hx
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (ratio_bounds hn).2.1 hx.le
  filter_upwards [eventually_ge_atTop (bits 5),large] with n hn hx
  rw [div_right_comm _ _ (2:ℝ)]
  exact div_le_div_of_nonneg_right (ratio_bounds hn).2.2 hx.le

theorem no_constant (K : ℝ) :
    ∃ n : ℕ, ∃ f : Cube (Fin n) → Bit,
      nonconstant f ∧ K*cost (adaptive (Fin n)) f < cost (classical (Fin n)) f := by
  have low := spread_limit.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have large := logn_top.eventually (eventually_gt_atTop (max 0 (2*K)))
  obtain ⟨n,hn,h,l⟩ := ((eventually_ge_atTop (bits 5)).and (low.and large)).exists
  obtain ⟨f,hf,h',_⟩ := joint hn
  have hp := positive_cost hf (P:=adaptive (Fin n)) (Or.inl rfl)
  refine ⟨n,f,hf,?_⟩
  have hx : 0 < logb 2 n := (le_max_left _ _).trans_lt l
  have hk : 2*K < logb 2 n := (le_max_right _ _).trans_lt l
  have hv := (lt_div_iff₀ hx).mp (show (1:ℝ)/2 < spread n/logb 2 n from h)
  exact (lt_div_iff₀ (by linarith)).mp ((show K < spread n by linarith).trans_le h')

end WeakQueries
