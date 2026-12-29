module

public import Proofs.TailSlope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

def endpoint (h : ℝ) (b R x : ℝ≥0) : ℝ := (x:ℝ)*tilt h b R/(R*tilt h b x)
def tailLoss (h : ℝ) (b R x : ℝ≥0) : ℝ :=
  max 0 (Real.log (tilt h b x)-Real.log (tilt h b R)) + max 0 (endpoint h b R x-1)/h

variable {R : ℝ≥0}

theorem endpoint_low (hh : 0 < h) (hhb : h*b < 1) (hr : 0 < R)
    {x : ℝ≥0} (hx : x ≤ R) : endpoint h b R x ≤ 1 := by
  have hu := tilt_pos hh hhb x
  rw [endpoint,div_le_one (by positivity)]
  unfold tilt
  linarith only [mul_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ R from hx)) (sub_nonneg.mpr hhb.le)]

theorem tail_low (hh : 0 < h) (hhb : h*b < 1) (hr : 0 < R)
    {x : ℝ≥0} (hx : x ≤ R) : tailLoss h b R x = 0 := by
  have ht : tilt h b x ≤ tilt h b R := by unfold tilt;gcongr
  rw [tailLoss,max_eq_left (sub_nonpos.mpr (endpoint_low hh hhb hr hx)),
    max_eq_left (sub_nonpos.mpr (Real.log_le_log (tilt_pos hh hhb x) ht)),zero_div,zero_add]

theorem tail_chord (hh : 0 < h) (_hh' : h ≤ 1) (hhb : h*b < 1)
    (hr : 1 ≤ R) (F : Matrix κ ι ℂ) (i : ι) (w : ι → ℝ≥0) (x : ℝ≥0) :
    let f := fun t => normalDet h b F (update w i t)
    let q := endpoint h b R x
    q*Real.log (f R)+(1-q)*Real.log (f 0) ≤ Real.log (f x)+(1+val F 1 F i)*tailLoss h b R x := by
  intro f q
  have hR : (1:ℝ) ≤ R := hr
  have hR' : (0:ℝ) < R := zero_lt_one.trans_le hR
  have ht := tilt_pos hh hhb R
  have hu := tilt_pos hh hhb x
  have h0 := tilt_pos hh hhb 0
  have hq : 0 ≤ q := by unfold q endpoint;positivity
  have hp (t) : 0 < f t := normal_positive hh hhb _ _
  let z := update w i 0
  let v := powerDiag F i z
  let L := val F 1 F i
  have hv : 0 ≤ v := val_pos (powerW_psd _ _) _ _
  have hvL : v ≤ L := power_leverage _ _ _
  have hL : 0 ≤ L := hv.trans hvL
  let A := powerDet F z / (∏ j ∈ univ.erase i, tilt h b (w j))
  have ha : 0 < A := div_pos (zero_lt_one.trans_le (power_ge_one _ _))
    (prod_pos fun _ _ => tilt_pos hh hhb _)
  have he (t : ℝ≥0) : f t = A*(1+t*v)/tilt h b t := by
    unfold f
    rw [normalDet,power_update F w i t,←mul_prod_erase _ _ (mem_univ i),update_self,
      show (∏ j ∈ univ.erase i, tilt h b (update w i t j)) = ∏ j ∈ univ.erase i, tilt h b (w j) from
        prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]]
    unfold A v z;ring
  rcases le_total x R with hx|hx
  · rw [tail_low hh hhb hR' hx,mul_zero,add_zero]
    apply power_log_chord (hp x) (hp R) (hp 0) hq (endpoint_low hh hhb hR' hx)
    rw [he,he,he]
    unfold q endpoint
    field_simp
    simp only [tilt,NNReal.coe_zero];ring
  have hx' : (R:ℝ) ≤ x := hx
  have hq1 : 1 ≤ q := by
    unfold q endpoint;rw [one_le_div (by positivity)];unfold tilt
    linarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hhb.le)]
  have he' (t : ℝ≥0) : Real.log (f t) =
      Real.log A + Real.log (1+t*v)-Real.log (tilt h b t) := by
    rw [he,Real.log_div (by positivity) (tilt_pos hh hhb _).ne',Real.log_mul ha.ne' (by positivity)]
  have hstep : Real.log (f R) - Real.log (f x) ≤
      max 0 (Real.log (tilt h b x)-Real.log (tilt h b R)) := by
    rw [he',he']
    apply le_trans _ (le_max_right _ _)
    linarith [Real.log_le_log (show (0:ℝ) < 1+R*v by positivity)
      (show 1+(R:ℝ)*v ≤ 1+x*v by gcongr)]
  have hext : Real.log (f R)-Real.log (f 0) ≤ (1+L)/h := by
    rw [←Real.log_div (hp R).ne' (hp 0).ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (hp R) (hp 0))).trans (le_trans (sub_le_self _ zero_le_one) ?_)
    rw [he,he,NNReal.coe_zero,zero_mul,add_zero,mul_one]
    have h01 : tilt h b 0 ≤ 1 := by
      unfold tilt;rw [NNReal.coe_zero];nlinarith [mul_nonneg hh.le (show 0 ≤ (b:ℝ) from b.2)]
    have hrx : h*R ≤ tilt h b R := by unfold tilt;linarith
    have hu' : 1+(R:ℝ)*v ≤ R*(1+L) := by linarith [mul_le_mul_of_nonneg_left hvL hR'.le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hrx (show 0 ≤ 1+L by positivity),
      mul_le_mul_of_nonneg_right h01 (show 0 ≤ 1+(R:ℝ)*v by positivity)]
  change _ ≤ _ + (1+L)*(max 0 (Real.log (tilt h b x)-Real.log (tilt h b R)) + max 0 (q-1)/h)
  rw [max_eq_right (sub_nonneg.mpr hq1),mul_add (1+L),show (1+L)*((q-1)/h)=(q-1)*((1+L)/h) by ring]
  linarith only [hstep,mul_le_mul_of_nonneg_left hext (sub_nonneg.mpr hq1),
    mul_nonneg hL (le_max_left 0 (Real.log (tilt h b x)-Real.log (tilt h b R)))]

end ManovaMoments
