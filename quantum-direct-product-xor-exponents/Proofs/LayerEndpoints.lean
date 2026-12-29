module

public import Proofs.LayerPrice
public import Proofs.LayerCurve
public import Proofs.LayerSym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Values of the XOR exponent at the first nonzero rate and at the threshold. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {r : ℝ}


open Filter Topology
def layerRate (n h : ℕ) (r : ℝ) := biasRate code (signed (uniformLaw (Label n h)) target) r

theorem layer_limit (hh : 2*h<n) (hr : 0 ≤ r) :
    Tendsto (root (worstBias (code (n:=n) (h:=h)) target r)) atTop (𝓝 (layerRate n h r)) := by
  let _ := layer_nonempty hh
  rw [transitive_bias (transitive n h)]
  exact bias_limit _ (uniform_law _) target_sq hr

theorem rate_bound (hn : b+2*h=n) (hb : 0 < b) (hz : 0 < z) (hz' : z < 1) :
    layerRate n h r ≤ z ^ (-r) * responseAt b z h := by
  rw [←Real.sqrt_sq (response_bounds hb hz hz'.le).1.le,←layer_price hn hb hz hz'.le]
  refine csInf_le ⟨0,?_⟩ ⟨z,hz,hz',rfl⟩
  rintro a ⟨w,hw,_,rfl⟩
  positivity

theorem rate_ge (hn : b+2*h=n) (hb : 0 < b) {c : ℝ}
    (hc : ∀ z : ℝ, 0 < z → z < 1 → c ≤ z ^ (-r) * responseAt b z h) : c ≤ layerRate n h r := by
  refine le_csInf ⟨_,1/2,by norm_num,by norm_num,rfl⟩ ?_
  rintro a ⟨w,hw,hw',rfl⟩
  rw [layer_price hn hb hw hw'.le,Real.sqrt_sq (response_bounds hb hw hw'.le).1.le]
  exact hc _ hw hw'

theorem rate_zero (hn : b+2*h=n) (hb : 0 < b) (hr : r < 1) : layerRate n h r = 0 := by
  have ht : Tendsto (fun z : ℝ => z ^ (1-r)) (𝓝[>] 0) (𝓝 0) := by
    have H := (continuousAt_id (x:=(0:ℝ))).rpow_const (p:=1-r) (Or.inr (by linarith))
    simpa [Real.zero_rpow (show 1-r ≠ 0 by linarith)] using H.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  refine le_antisymm (ge_of_tendsto ht ?_) (bias_lower _ _ _)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with z hz hz'
  change 0 < z at hz
  change z < 1 at hz'
  rw [sub_eq_add_neg,Real.rpow_add hz,Real.rpow_one,mul_comm]
  exact (rate_bound hn hb hz hz').trans
    (mul_le_mul_of_nonneg_left (response_bounds hb hz hz'.le).2 (by positivity))

theorem first_estimate (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    ratio b j ≤ z ^ (-(1:ℝ)) * responseAt b z j ∧
    z ^ (-(1:ℝ)) * responseAt b z j ≤ ratio b j + z^2 := by
  rw [Real.rpow_neg hz.le,Real.rpow_one]
  cases j with
  | zero =>
    rw [responseAt,inv_mul_cancel₀ hz.ne',show ratio b 0 = 1 by simp [ratio,hb.ne']]
    exact ⟨le_rfl,by linarith [sq_nonneg z]⟩
  | succ j =>
    have hu := ratio_pos (j:=j+1) hb
    have hu' := ratio_le (j:=j+1) hb
    obtain ⟨ht,ht'⟩ := response_bounds (j:=j) hb hz hz'
    rw [responseAt,step,←mul_div_assoc,inv_mul_cancel_left₀ hz.ne',
      le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor
    · nlinarith only [mul_nonneg (mul_nonneg hz.le ht.le)
        (sub_nonneg.mpr (pow_le_one₀ hu.le hu' (n:=2)))]
    nlinarith only [mul_le_mul_of_nonneg_left ht' hz.le,
      mul_nonneg (show 0 ≤ ratio b (j+1)+z^2 by positivity)
        (show 0 ≤ ratio b (j+1)*z*responseAt b z j by positivity)]

theorem rate_first (hn : b+2*h=n) (hb : 0 < b) : layerRate n h 1 = ratio b h := by
  refine le_antisymm ?_ (rate_ge hn hb fun _ hz hz' => (first_estimate hb hz hz'.le).1)
  have ht : Tendsto (fun z : ℝ => ratio b h + z^2) (𝓝[>] 0) (𝓝 (ratio b h)) := by
    simpa using (tendsto_const_nhds (x:=ratio b h)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (a:=(0:ℝ)) (s:=Set.Ioi (0:ℝ)) tendsto_id).pow 2)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with z hz hz'
  change 0 < z at hz
  change z < 1 at hz'
  exact (rate_bound hn hb hz hz').trans (first_estimate hb hz hz'.le).2

theorem slope_lower {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 1) (ha : 0 < a) :
    ∃ z,0 < z ∧ z < 1 ∧ f z < f 1 := by
  have ht := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  obtain ⟨z,hz,hz',he⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
      ((show ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 from self_mem_nhdsWithin).and
        (ht.eventually (lt_mem_nhds ha)))).exists
  change 0 < slope f 1 z at he
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hz'),zero_mul] at he
  exact ⟨z,hz,hz',sub_neg.mp he⟩

theorem rate_one (hn : b+2*h=n) (hb : 0 < b) : layerRate n h r = 1 ↔ exponent b h ≤ r := by
  have d : HasDerivAt (fun z : ℝ => z ^ (-r) * responseAt b z h) (exponent b h-r) 1 := by
    have H := ((hasDerivAt_id' (1:ℝ)).rpow_const (p:=-r) (Or.inl one_ne_zero)).mul
      (tangent (j:=h) hb)
    simp [at_one hb] at H
    rw [sub_eq_add_neg,add_comm]
    exact H
  have he : (1:ℝ)^(-r) * responseAt b 1 h = 1 := by simp [at_one hb]
  constructor
  · intro h'
    by_contra! hr
    obtain ⟨z,hz,hz',hlt⟩ := slope_lower d (sub_pos.mpr hr)
    exact lt_irrefl _ (((rate_bound hn hb hz hz').trans_lt hlt).trans_eq (he.trans h'.symm))
  intro hr
  apply le_antisymm
  · rw [←he]
    apply ge_of_tendsto (d.continuousAt.continuousWithinAt (s:=Set.Iio 1)).tendsto
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with z hz' hz
    exact rate_bound hn hb hz hz'
  refine rate_ge hn hb fun z hz hz' => ?_
  rw [Real.rpow_neg hz.le,le_inv_mul_iff₀ (by positivity),mul_one]
  exact (Real.rpow_le_rpow_of_exponent_ge hz hz'.le hr).trans (envelope hb hz hz'.le)

end DirectProduct.Layers
