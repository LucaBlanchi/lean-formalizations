module

public import Proofs.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative propagation of the ramp through one clock and a cascade. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {L T n : ℕ} {a : ℝ}

namespace Timed
variable (C : Timed enc F d) {q : ℕ}

theorem ramp_single (x : X) (hf : |F x|=1) (ha : 0 ≤ a)
    (hL : 0 < L) (hd : 0 ≤ d x) (hd' : 2*d x+2 ≤ L) :
    size T (C.output x (ramp L a) - F x • ramp L (a+d x)) ≤ C.costAt x * tickCost L := by
  let J := C.jets x
  let h := (L:ℝ)⁻¹
  have hh : 0 ≤ h := by unfold h;positivity
  let s := ramp L a
  let b := F x • ramp L (a+d x)
  let m := fun t => J.rising (time L a t) h
  have hh' : h ≤ 1/2 := by
    rw [show h = 1/(L:ℝ) from (one_div _).symm,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb : d x*h ≤ 1/2 := by
    unfold h;rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : m 0 = 0 := by
    have e : time L a 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simpa) hh
    rw [show m 0 = J.rising (time L a 0) h from rfl,Jet.rising,ite_eq_left (by linarith)]
    exact J.traj_start ha L
  let e := C.advanceErr x s m
  let u := C.advanceOut x s m - b
  have out (i : ℕ) (hi : i ∉ active L a) : e i = 0 ∧ u i = 0 := by
    obtain ⟨hl,hr,_⟩ := outside hL ha hi hd (by linarith : d x ≤ L)
    change (C.step x (s i) (m i)).2 - m (i+1) = 0 ∧
      (C.step x (s i) (m i)).1 - F x * ramp L (a+d x) i = 0
    rw [C.realization]
    unfold s m ramp
    rw [time_succ,time_add]
    rw [time_succ] at hr
    rw [J.rise_zero hh hh' (mul_nonneg hd hh) hb hl hr]
    exact ⟨sub_self _,sub_self _⟩
  have me (i) : mag (e i) ≤ J.memCost*h^4 := by
    unfold e advanceErr
    rw [C.realization]
    unfold m
    rw [time_succ]
    exact (J.rise_errors hf hh hh' (mul_nonneg hd hh) hb _).1
  have ue (i) : |u i| ≤ J.outCost*h^3 := by
    change |(C.step x (s i) (m i)).1 - F x * rise (time L (a+d x) i)| ≤ _
    rw [C.realization,time_add]
    exact (J.rise_errors hf hh hh' (mul_nonneg hd hh) hb _).2
  have hl : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by exact_mod_cast hL)
  have he : ∑ i ∈ range T,mag (e i) ≤ 8*J.memCost*tickCost L := by
    refine (active_sum (mul_nonneg J.memCost_nonneg (pow_nonneg hh 4)) me
      (a:=a) (L:=L) (fun i hi => by rw [(out i hi).1];simp [mag])).trans ?_
    have ha' : (L:ℝ)*h=1 := mul_inv_cancel₀ (by positivity)
    rw [pow_succ h 3]
    calc
      _ = 8*J.memCost*(1*h^3) := by
        conv => rhs; rw [← ha']
        ring
      _ ≤ _ := by
        unfold tickCost
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (pow_nonneg hh 3))
          (mul_nonneg (by norm_num) J.memCost_nonneg)
  have hu : size T u ≤ 3*J.outCost*tickCost L := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) J.outCost_nonneg)
      (tickCost_pos hL).le)
    rw [size_sq]
    refine (active_sum (sq_nonneg (J.outCost*h^3))
      (b:=fun i => (u i)^2) (fun i => sq_le_sq.mpr ((ue i).trans (le_abs_self _)))
      (a:=a) (L:=L) (fun i hi => by rw [(out i hi).2];simp)).trans ?_
    change _ ≤ (3*J.outCost*(Real.sqrt L * h^3))^2
    rw [mul_pow (3*J.outCost),mul_pow (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sq_nonneg (J.outCost*h^3))]
  refine (C.perturb_bound x s b m hm T).trans ((add_le_add he hu).trans ?_)
  rw [← add_mul]
  exact le_rfl

def price (q : ℕ) (x : X) := if F x * C.cheap x q = 0 then (0:ℝ) else 1+C.costAt x

theorem price_nonneg (q : ℕ) (x : X) : 0 ≤ C.price q x := by
  unfold price
  split
  · exact le_rfl
  exact add_nonneg zero_le_one (C.costAt_nonneg _)

theorem ramp_price (x : X) (hf : F x*F x=1) (ha : 0 ≤ a)
    (hL : 0 < L) (hd : 0 ≤ d x) (hd' : 2*d x+2 ≤ L) (hq : 0 < q) (hb : d x ≤ q) :
    size T (C.output x (ramp L a) - F x • ramp L (a+d x)) ≤ C.price q x * tickCost L := by
  unfold price
  split
  next hz =>
    obtain ⟨e,he⟩ := C.cheap_zero x hf hb hq hz
    have ht : C.output x (ramp L a) = F x • ramp L (a+d x) := by
      funext t
      rw [he,e,Pi.smul_apply,smul_eq_mul]
      split
      next h =>
        simp only [ramp,time,Nat.cast_sub h]
        ring_nf
      next h =>
        have h' : (t:ℝ) ≤ q := by exact_mod_cast le_of_not_ge h
        rw [ramp_zero L (by linarith),mul_zero]
    rw [ht,sub_self,zero_mul]
    simp [size,mag,dot,samples]
  exact (C.ramp_single _ (abs_of_sign hf) ha hL hd hd').trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (tickCost_pos hL).le)

theorem ramp_chain (hf : ∀ x,F x*F x=1) (hL : 0 < L)
    (hd : ∀ x,0 ≤ d x) (hd' : ∀ x,2*d x+2 ≤ L) (hq : 0 < q) (hb : ∀ x,d x ≤ q)
    (w : Word X n) (ha : 0 ≤ a)
    {c : ℝ} (hc : |c|=1) (s : Signal) :
    size T ((C.chain n).output w s - (c * ∏ i,F (w i)) • ramp L (a + ∑ i,d (w i))) ≤
      size T (s-c • ramp L a) + (∑ i,C.price q (w i))*tickCost L := by
  induction n generalizing a c s with
  | zero =>
    simp only [Fintype.prod_empty,Fintype.sum_empty,mul_one,add_zero,zero_mul]
    exact le_rfl
  | succ n ih =>
    rw [chain_step,Fin.prod_univ_succ,Fin.sum_univ_succ,← mul_assoc,← add_assoc]
    have ht := ih (tail w) (add_nonneg ha (hd (w 0)))
      (show |c * F (w 0)|=1 by rw [abs_mul,hc,abs_of_sign (hf _),one_mul]) (C.output (w 0) s)
    refine ht.trans ?_
    let v := C.output (w 0) (c • ramp L a)
    have h₁ := C.size_stable (T:=T) (w 0) s (c • ramp L a)
    have h₂ : size T (v - (c * F (w 0)) • ramp L (a+d (w 0))) ≤
        C.price q (w 0) * tickCost L := by
      unfold v
      rw [C.homogeneous,mul_smul,← smul_sub,size]
      have e (b : Signal) : samples T (c • b) = c • samples T b := rfl
      rw [e,mag_scale,hc,one_mul]
      exact C.ramp_price _ (hf _) ha hL (hd _) (hd' _) hq (hb _)
    have h₄ := (size_triangle _ _ _).trans (add_le_add h₁ h₂)
    rw [Fin.sum_univ_succ]
    unfold tail
    linarith only [h₄]

end Timed
end DirectProduct.Clock
