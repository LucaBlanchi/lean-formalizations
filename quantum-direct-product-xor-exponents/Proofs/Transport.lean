module

public import Proofs.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative propagation of the packet through one clock and a cascade. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {L T n : ℕ} {a : ℝ}

def tickCost (L : ℕ) := Real.sqrt L * (L:ℝ)⁻¹^3

theorem tickCost_pos (hL : 0 < L) : 0 < tickCost L := by unfold tickCost;positivity

namespace Timed
variable (C : Timed enc F d)

def costAt (x : X) := 8 * (C.jets x).memCost + 3 * (C.jets x).outCost

theorem costAt_nonneg (x : X) : 0 ≤ C.costAt x := by
  unfold costAt
  have := (C.jets x).memCost_nonneg
  have := (C.jets x).outCost_nonneg
  positivity

theorem single (x : X) (hf : |F x|=1) (ha : 0 ≤ a)
    (hL : 0 < L) (hd : 0 ≤ d x) (hd' : d x ≤ L) :
    size T (C.output x (packet L a) - F x • packet L (a+d x)) ≤ C.costAt x * tickCost L := by
  let J := C.jets x
  let h := (L:ℝ)⁻¹
  have hh : 0 ≤ h := by unfold h;positivity
  let s := packet L a
  let b := F x • packet L (a+d x)
  let m := fun t => J.trajectory (time L a t) h
  have hm : m 0 = 0 := J.traj_start ha L
  let e := C.advanceErr x s m
  let u := C.advanceOut x s m - b
  have out (i : ℕ) (hi : i ∉ active L a) : e i = 0 ∧ u i = 0 := by
    obtain ⟨hl,hr,ht⟩ := outside hL ha hi hd hd'
    have hz : C.step x (s i) (m i) = 0 := by
      rw [C.realization]
      simp only [s,packet,wave_out _ hl,m,J.traj_out hl]
      exact map_zero _
    change (C.step x (s i) (m i)).2 - m (i+1) = 0 ∧
      (C.step x (s i) (m i)).1 - F x * packet L (a+d x) i = 0
    rw [hz,packet,wave_out _ ht]
    simp [m,J.traj_out hr]
  have me (i) : mag (e i) ≤ J.memCost*h^4 := by
    unfold e advanceErr
    rw [C.realization]
    unfold m
    rw [time_succ]
    exact J.memory_error _ hh
  have ue (i) : |u i| ≤ J.outCost*h^3 := by
    change |(C.step x (s i) (m i)).1 - F x * wave 0 (time L (a+d x) i)| ≤ _
    rw [C.realization,time_add]
    exact J.scalar_error _ hf hh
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

theorem homogeneous (x : X) (s : Signal) (c : ℝ) :
    C.output x (c • s) = c • C.output x s := by
  have e (a : ℝ) (u : Vec C.Mem) : C.step x (c*a) (c • u) = c • C.step x a u := by
    rw [C.realization,C.realization]
    exact map_smul (C.S x).act c (a,u)
  have h (t) : C.mem x (c • s) t = c • C.mem x s t := by
    induction t with
    | zero => simp [mem]
    | succ t ih =>
      rw [mem,mem,ih,Pi.smul_apply,smul_eq_mul,e]
      rfl
  ext i
  simp only [output,h,Pi.smul_apply,smul_eq_mul,e,Prod.smul_fst]

def constant [Fintype X] := 1 + ∑ x,C.costAt x

theorem constant_pos [Fintype X] : 0 < C.constant :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun x _ => C.costAt_nonneg x)

theorem cascade_bound [Fintype X] (hf : ∀ x,|F x|=1) (hL : 0 < L)
    (hd : ∀ x,0 ≤ d x) (hd' : ∀ x,d x ≤ L) (w : Word X n) (ha : 0 ≤ a)
    {c : ℝ} (hc : |c|=1) (s : Signal) :
    size T ((C.chain n).output w s - (c * ∏ i,F (w i)) • packet L (a + ∑ i,d (w i))) ≤
      size T (s-c • packet L a) + n*C.constant*tickCost L := by
  induction n generalizing a c s with
  | zero =>
    simp only [Fintype.prod_empty,Fintype.sum_empty,mul_one,add_zero,Nat.cast_zero,zero_mul]
    exact le_rfl
  | succ n ih =>
    rw [chain_step,Fin.prod_univ_succ,Fin.sum_univ_succ,← mul_assoc,← add_assoc]
    have ht := ih (tail w) (add_nonneg ha (hd (w 0)))
      (show |c * F (w 0)|=1 by rw [abs_mul,hc,hf,one_mul]) (C.output (w 0) s)
    refine ht.trans ?_
    let v := C.output (w 0) (c • packet L a)
    have h₁ := C.size_stable (T:=T) (w 0) s (c • packet L a)
    have h₂ : size T (v - (c * F (w 0)) • packet L (a+d (w 0))) ≤
        C.costAt (w 0) * tickCost L := by
      unfold v
      rw [C.homogeneous,mul_smul,← smul_sub,size]
      have e (b : Signal) : samples T (c • b) = c • samples T b := rfl
      rw [e,mag_scale,hc,one_mul]
      exact C.single _ (hf _) ha hL (hd _) (hd' _)
    have h₃ : C.costAt (w 0) ≤ C.constant := by
      exact (single_le_sum (f:=C.costAt) (fun x _ => C.costAt_nonneg x) (mem_univ _)).trans
        (le_add_of_nonneg_left zero_le_one)
    have h₄ := (size_triangle _ _ _).trans (add_le_add h₁ h₂)
    push_cast
    linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (tickCost_pos hL).le]

end Timed
end DirectProduct.Clock
