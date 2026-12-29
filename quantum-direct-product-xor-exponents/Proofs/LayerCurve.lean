module

public import Proofs.LayerDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Tangent exponent and matching global power envelope. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ}


def exponent (b j : ℕ) : ℝ := ((b:ℝ)+2*j+1)/(b+1)

def slopeFactor (u : ℝ) := (1-u)/(1+u)

theorem exponent_step (hb : 0 < b) (j : ℕ) :
    exponent b (j+1) = 1+slopeFactor (ratio b (j+1))*(1+exponent b j) := by
  unfold exponent slopeFactor ratio;push_cast;field_simp;ring

theorem at_one (hb : 0 < b) : responseAt b 1 j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hu := ratio_pos (j:=j+1) hb
    rw [responseAt,step,ih]
    field_simp;ring

theorem tangent (hb : 0 < b) : HasDerivAt (fun z => responseAt b z j) (exponent b j) 1 := by
  induction j with
  | zero =>
    rw [show exponent b 0 = 1 by simp [exponent];positivity]
    exact hasDerivAt_id' _
  | succ j ih =>
    let u := ratio b (j+1)
    have hu : 0 < u := ratio_pos hb
    have d := hasDerivAt_id' (1:ℝ)
    have a := d.mul ((d.mul ih).const_add u)
    have c := (((d.const_mul u).mul ih).const_add 1)
    have he := a.div c (by dsimp;rw [at_one hb];positivity)
    simp only [Pi.mul_apply,at_one hb] at he
    rw [exponent_step hb]
    convert he using 1
    · ext;rw [responseAt];rfl
    · change 1 + slopeFactor u * (1 + exponent b j) = _
      unfold slopeFactor;field_simp;ring

theorem power_compare {u x : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hx : 0 < x) (hx' : x ≤ 1) :
    x ^ slopeFactor u ≤ (u+x)/(1+u*x) := by
  let L (s : ℝ) := Real.log (u+s) - Real.log (1+u*s) - slopeFactor u * Real.log s
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt L
      (1/(u+s) - (u*1)/(1+u*s) - slopeFactor u * (1/s)) s := by
    have d := hasDerivAt_id' s
    exact (((d.const_add u).log (by dsimp;positivity)).sub
      (((d.const_mul u).const_add 1).log (by dsimp;positivity))).sub
      ((d.log hs.ne').const_mul _)
  have he : AntitoneOn L (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun s hs =>
      (hd s hs).continuousAt.continuousWithinAt) (fun s hs =>
      (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have h : 0 < s := interior_subset hs
    rw [(hd s h).deriv]
    unfold slopeFactor;field_simp
    nlinarith only [mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hu')) (sq_nonneg (1-s))]
  have ha := he (show x ∈ Set.Ioi (0 : ℝ) from hx) (show (1:ℝ) ∈ Set.Ioi 0 from one_pos) hx'
  rw [show L 1 = 0 by simp [L,add_comm]] at ha
  unfold L at ha
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hx,
    Real.log_div (by positivity) (by positivity)]
  exact sub_nonneg.mp ha

theorem envelope (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    z ^ exponent b j ≤ responseAt b z j := by
  induction j with
  | zero =>
    rw [show exponent b 0 = 1 by simp [exponent];positivity, Real.rpow_one];exact le_rfl
  | succ j ih =>
    obtain ⟨ht,ht'⟩ := response_bounds (j:=j) hb hz hz'
    rw [exponent_step hb,Real.rpow_add hz,Real.rpow_one,mul_comm (slopeFactor _),
      Real.rpow_mul hz.le,Real.rpow_add hz,Real.rpow_one,responseAt,step,mul_div_assoc,mul_assoc (ratio _ _)]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left ih hz.le) (div_nonneg (sub_nonneg.mpr (ratio_le hb))
        (add_nonneg zero_le_one (ratio_pos hb).le))).trans
      (power_compare (ratio_pos hb) (ratio_le hb) (by positivity)
        ((mul_le_of_le_one_left ht.le hz').trans (ht'.trans hz')))) hz.le

end DirectProduct.Layers
