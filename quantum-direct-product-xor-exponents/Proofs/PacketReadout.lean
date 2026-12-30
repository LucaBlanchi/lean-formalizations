module

public import Proofs.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding a delay to an integer and reading the packet by a fixed projection. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {L T n m : ℕ} {a b : ℝ}

theorem shift_norm (hL : 0 < L) (hT : m + 6*L ≤ T) :
    power T (packet L m) = power T (packet L 0) := by
  let k := T-m
  have hp : (0:ℝ) < L := by positivity
  have e : power T (packet L 0) = power k (packet L 0) := by
    symm
    refine sum_subset (range_mono (Nat.sub_le _ _)) ?_
    intro i _ hi
    have hh : 6*L ≤ i := by rw [mem_range] at hi;unfold k at hi;omega
    have h : (6:ℝ)*L ≤ i := by exact_mod_cast hh
    have he : 5 < time L 0 i := by
      rw [time,sub_zero,←div_eq_mul_inv,lt_div_iff₀ hp];linarith
    rw [packet,wave_out _ (Or.inr he),zero_pow (by decide : 2 ≠ 0)]
  rw [e,power,power,show T=m+k by unfold k;omega,sum_range_add]
  have z : ∑ i ∈ range m,(packet L m i)^2 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have h : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
    have he : time L m i < 1 := by
      rw [time,←div_eq_mul_inv,div_lt_iff₀ hp];linarith
    rw [packet,wave_out _ (Or.inl he),zero_pow (by decide : 2 ≠ 0)]
  rw [z,zero_add]
  exact sum_congr rfl fun i _ => by simp [packet,time]

theorem shift_dist (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ L) :
    size T (packet L (a+b)-packet L a) ≤ 3 * Real.sqrt L * (B 1 * (b*(L:ℝ)⁻¹)) := by
  let k := B 1 * (b*(L:ℝ)⁻¹)
  have hk : 0 ≤ k := by unfold k;have := B_pos 1;positivity
  have he (t : ℕ) : |(packet L (a+b)-packet L a) t| ≤ k := by
    have h := taylor_wave 0 0 (time L a t) (-(b*(L:ℝ)⁻¹))
    rw [approx,abs_neg,abs_of_nonneg (by positivity : 0 ≤ b*(L:ℝ)⁻¹),pow_one,← sub_eq_add_neg] at h
    simpa only [packet,time_add,Pi.sub_apply] using h
  have hz (t : ℕ) (ht : t ∉ active L a) : ((packet L (a+b)-packet L a) t)^2 = 0 := by
    obtain ⟨hl,_,hr⟩ := outside hL ha ht hb hb'
    simp [packet,wave_out _ hl,wave_out _ hr]
  change _ ≤ 3 * Real.sqrt L * k
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq]
  refine (active_sum (sq_nonneg k) (fun i => sq_le_sq.mpr ((he i).trans (le_abs_self _))) hz).trans ?_
  rw [mul_pow (3*Real.sqrt L) k,mul_pow 3 (Real.sqrt L),Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sq_nonneg k)]

theorem size_sign (T : ℕ) (s u : Signal) {c : ℝ} (hc : |c|=1) :
    size T (c • s - c • u) = size T (s-u) := by
  rw [←smul_sub,size]
  have e : samples T (c • (s-u)) = c • samples T (s-u) := rfl
  rw [e,mag_scale,hc,one_mul];rfl

theorem dot_readout {u s : Signal} {p c ε : ℝ}
    (hp : 0 < p) (hb : dot (samples T u) (samples T u) = p^2) (hc : c*c=1)
    (he : size T (s - c • u) ≤ ε*p) :
    1-ε ≤ c * (p⁻¹ * dot (p⁻¹ • samples T u) (samples T s)) := by
  let b := samples T u
  let v := samples T s - c • b
  have hv : mag v ≤ ε*p := by
    unfold size at he
    have eq : samples T (s - c • u) = v := by
      rfl
    rwa [eq] at he
  change dot b b = p^2 at hb
  have h : |dot (c • b) v| ≤ p * mag v := by
    rw [← abs_of_nonneg (show 0 ≤ p*mag v from mul_nonneg hp.le (mag_nonneg _))]
    apply sq_le_sq.mp
    rw [mul_pow,mag_sq]
    have ht := dot_bound (c • b) v
    rw [dot_scale b (c • b),scale_right,←mul_assoc,hc,one_mul,hb] at ht
    exact ht
  have h' := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_left hv hp.le))).1
  unfold v at h'
  rw [sub_right,dot_scale,dot_scale,scale_right,←mul_assoc c c,hc,hb] at h'
  rw [dot_scale]
  field_simp
  nlinarith

end DirectProduct.Clock
