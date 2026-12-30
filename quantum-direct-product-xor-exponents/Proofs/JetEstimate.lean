module

public import Proofs.ClockError
public import Proofs.PulseTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single tick has a fourth-order residual in memory and a third-order
residual in the emitted scalar. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {W : Type} [Fintype W] {S : Stage W} {f d h : ℝ} (J : Jet S f d)

def coeff (m : ℕ) (x h : ℝ) := h^m * wave m x
def predicted (m : ℕ) (x h : ℝ) := h^m * approx m x h (3-m)

theorem prediction_error {m : ℕ} (hm : m ≤ 3) (x : ℝ) (hh : 0 ≤ h) :
    |predicted m x h - coeff m (x+h) h| ≤ B 4 * h^4 := by
  rw [predicted,coeff,abs_sub_comm,←mul_sub,abs_mul,abs_pow,abs_of_nonneg hh]
  refine (mul_le_mul_of_nonneg_left (taylor_wave m (3-m) x h) (by positivity)).trans ?_
  rw [abs_of_nonneg hh,mul_left_comm,←pow_add,show m + (3-m+1) = 4 by omega]

def Jet.combine (a : ℕ → ℝ) : Vec W := a 0 • J.v + a 1 • J.r + a 2 • J.w + a 3 • J.l

def Jet.trajectory (x h : ℝ) : Vec W := J.combine (fun m => coeff m x h)
def Jet.emit (x h : ℝ) := f * approx 0 x (-d*h) 2 + J.e * coeff 3 x h

theorem Jet.expand (x h : ℝ) :
    S.act (wave 0 x,J.trajectory x h) =
      (J.emit x h,J.combine (fun m => predicted m x h)) := by
  have eq : (wave 0 x,J.trajectory x h) =
      coeff 0 x h • ((1:ℝ),J.v) + coeff 1 x h • ((0:ℝ),J.r) +
      coeff 2 x h • ((0:ℝ),J.w) + coeff 3 x h • ((0:ℝ),J.l) := by
    refine Prod.ext ?_ rfl
    simp [coeff]
  rw [eq,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    J.base,J.first,J.second,J.third]
  refine Prod.ext ?_ ?_
  · norm_num [emit,coeff,approx,Nat.factorial]
    ring
  ext i
  norm_num [combine,predicted,coeff,approx,Nat.factorial]
  ring

def Jet.memCost := B 4 * (mag J.v + mag J.r + mag J.w + mag J.l)
def Jet.outCost := B 3 * (|d|^3 + |J.e|)

theorem Jet.memCost_nonneg : 0 ≤ J.memCost := by
  unfold memCost
  exact mul_nonneg (B_pos _).le (add_nonneg (add_nonneg
    (add_nonneg (mag_nonneg _) (mag_nonneg _)) (mag_nonneg _)) (mag_nonneg _))

theorem Jet.outCost_nonneg : 0 ≤ J.outCost := by
  unfold outCost
  have := B_pos 3
  positivity

theorem Jet.memory_error (x : ℝ) (hh : 0 ≤ h) :
    mag ((S.act (wave 0 x,J.trajectory x h)).2 - J.trajectory (x+h) h) ≤
    J.memCost * h^4 := by
  let a := fun m => predicted m x h - coeff m (x+h) h
  have b (m : ℕ) (hm : m ≤ 3) (v : Vec W) :
      mag (a m • v) ≤ B 4 * h^4 * mag v := by
    rw [mag_scale]
    exact mul_le_mul_of_nonneg_right (prediction_error hm x hh) (mag_nonneg v)
  have he : (S.act (wave 0 x,J.trajectory x h)).2 - J.trajectory (x+h) h = J.combine a := by
    rw [J.expand]
    ext i
    simp [trajectory,combine,a]
    ring
  rw [he,combine]
  refine (mag_triangle _ _).trans ?_
  refine (add_le_add (mag_triangle _ _) (b 3 (by decide) J.l)).trans ?_
  refine (add_le_add (add_le_add (mag_triangle _ _) (b 2 (by decide) J.w)) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (b 0 (by decide) J.v) (b 1 (by decide) J.r))
    le_rfl) le_rfl).trans ?_
  unfold memCost
  exact le_of_eq (by ring)

theorem Jet.scalar_error (x : ℝ) (hf : |f|=1) (hh : 0 ≤ h) :
    |(S.act (wave 0 x,J.trajectory x h)).1 - f * wave 0 (x-d*h)| ≤ J.outCost*h^3 := by
  rw [J.expand]
  change |J.emit x h - _| ≤ _
  rw [emit,add_sub_right_comm,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,hf,one_mul,abs_sub_comm,abs_mul,coeff,abs_mul,abs_pow,abs_of_nonneg hh]
  have ht := taylor_wave 0 2 x (-d*h)
  rw [abs_mul,abs_neg,abs_of_nonneg hh,neg_mul,←sub_eq_add_neg] at ht
  rw [neg_mul]
  refine (add_le_add ht (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (wave_le 3 x) (pow_nonneg hh 3)) (abs_nonneg _))).trans ?_
  unfold outCost
  norm_num
  exact le_of_eq (by ring)

end DirectProduct.Clock
