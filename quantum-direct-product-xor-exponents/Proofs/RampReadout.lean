module

public import Proofs.RampTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Average over the final L ticks. The normalization is independent of the word. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {q L n T : ℕ} {a c K : ℝ}

def window (T L : ℕ) : Vec (Fin T) := fun i => if T-L ≤ i.val then 1 else 0

theorem window_dot (h : L ≤ T) (v : Vec (Fin T)) (hv : ∀ i,T-L ≤ i.val → v i=1) :
    dot (window T L) v = L := by
  have he : dot (window T L) v = ∑ i ∈ range T,if T-L ≤ i then (1:ℝ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    unfold window
    split
    next ht => simp [hv i ht]
    simp
  rw [he,← sum_filter]
  have hh : (range T).filter (fun i => T-L ≤ i) = Ico (T-L) T := by ext;simp [and_comm]
  rw [hh];simp [show T-(T-L)=L by omega]

theorem window_norm (h : L ≤ T) : dot (window T L) (window T L) = L :=
  window_dot h _ fun i hi => by simp [window,hi]

theorem ramp_estimate (hL : 0 < L) (hT : a + 3*L ≤ T) (ha : 0 ≤ a)
    (s : Signal) (hc : c*c=1)
    (he : size T (s-c • ramp L a) ≤ K * tickCost L) :
    1-K/(L:ℝ)^3 ≤ c * dot (window T L) (samples T s) / L := by
  have ht : L ≤ T := by exact_mod_cast (show (L:ℝ) ≤ T by linarith [Nat.cast_nonneg (α:=ℝ) L])
  have hw : dot (window T L) (samples T (ramp L a)) = L := by
    refine window_dot ht _ fun i hi => ramp_one hL ?_
    have h : (T:ℝ) - L ≤ i.val := by rw [← Nat.cast_sub ht];exact_mod_cast hi
    linarith
  let v := samples T s - c • samples T (ramp L a)
  have he' : mag v ≤ K * tickCost L := he
  have hu : |dot (c • window T L) v| ≤ Real.sqrt L * mag v := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt L * mag v from mul_nonneg (by positivity) (mag_nonneg _))]
    apply sq_le_sq.mp
    rw [mul_pow,mag_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh := dot_bound (c • window T L) v
    rw [dot_scale (window T L) (c • window T L),scale_right,←mul_assoc,hc,one_mul,window_norm ht] at hh
    exact hh
  have hh := (abs_le.mp (hu.trans (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _)))).1
  unfold v at hh
  rw [sub_right,dot_scale,dot_scale,scale_right,hw,←mul_assoc c c,hc,one_mul] at hh
  have hr : Real.sqrt L * (K * tickCost L) = K/(L:ℝ)^3*L := by
    unfold tickCost
    rw [← mul_assoc,mul_comm _ K,mul_assoc,←mul_assoc (Real.sqrt _),Real.mul_self_sqrt (by positivity)]
    ring
  rw [hr] at hh
  rw [le_div_iff₀ (by positivity : 0 < (L:ℝ))]
  linarith

namespace Timed
variable (C : Timed enc F d)

theorem ramp_protocol [Fintype X] (hf : ∀ x,F x*F x=1) (hL : 0 < L)
    (hd : ∀ x,0 ≤ d x) (hd' : ∀ x,2*d x+2 ≤ L) (hq : 0 < q) (hb : ∀ x,d x ≤ q)
    (hT : 3*L ≤ T) (ht : ∀ w : Word X n, (∑ i,d (w i)) + 3*L ≤ T) :
    ∃ R : ℝ,∃ f,0 < R ∧ R ≤ T ∧ Transition enc n (T-1) f ∧
      ∀ w,1-(∑ i,C.price q (w i))/(L:ℝ)^3 ≤ (∏ i,F (w i)) * f w * R := by
  let p := size T (ramp L 0)
  have hp' : p^2 = power T (ramp L 0) := size_sq T _
  have hl : (L:ℝ) ≤ p^2 := by
    rw [hp']
    have h : power T (packet L 0) ≤ power T (ramp L 0) := by
      refine sum_le_sum fun i _ => ?_
      unfold ramp rise packet
      split
      · exact le_rfl
      rw [wave,iteratedDeriv_zero]
      nlinarith [(pulse.nonneg : 0 ≤ pulse (time L 0 i)),(pulse.le_one : pulse (time L 0 i) ≤ 1)]
    exact (packet_lower hL hT).trans h
  have hp : 0 < p := by
    have hh : 0 ≤ p := mag_nonneg _
    nlinarith [show (0:ℝ)<L by positivity]
  have hn : p⁻¹*p⁻¹*power T (ramp L 0) = 1 := by rw [←hp'];field_simp
  have ht' : L ≤ T := by omega
  have hv : dot ((Real.sqrt L)⁻¹ • window T L) ((Real.sqrt L)⁻¹ • window T L) = 1 := by
    rw [dot_scale,scale_right,←mul_assoc,window_norm ht',←mul_inv,Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨p/Real.sqrt L,_,by positivity,?_,transition (C.chain n) hn _ hv,fun w => ?_⟩
  · have hh : (1:ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by exact_mod_cast hL)
    refine (div_le_self hp.le hh).trans ?_
    nlinarith [ramp_power L T,show (1:ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by omega)]
  have he := C.ramp_chain (T:=T) hf hL hd hd' hq hb w (le_refl 0) (c:=1) (by simp) (ramp L 0)
  simp only [one_mul,zero_add,one_smul,sub_self] at he
  have hz : size T 0 = 0 := by simp [size,mag,samples,dot]
  rw [hz,zero_add] at he
  refine (ramp_estimate hL (ht w) (sum_nonneg fun _ _ => hd _) _ (sign_product hf w) he).trans ?_
  rw [dot_scale]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt (by positivity)]

end Timed
end DirectProduct.Clock
