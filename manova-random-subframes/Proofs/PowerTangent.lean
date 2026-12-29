module

public import Proofs.PowerLog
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

theorem power_gap_scalar {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (he : v-1 = a*(u-1)) :
    Real.log v + a^2/4 * (Real.sqrt u-1)^2 ≤ a*(u-1) := by
  have hs : Real.sqrt v ≤ Real.sqrt u+1 := by
    have hu' := Real.sq_sqrt hu
    have hv' := Real.sq_sqrt hv.le
    nlinarith [Real.sqrt_nonneg u,Real.sqrt_nonneg v,mul_le_of_le_one_left hu ha']
  have ht : a*(Real.sqrt u-1)*(Real.sqrt u+1) = (Real.sqrt v-1)*(Real.sqrt v+1) := by
    linear_combination a * Real.sq_sqrt hu - Real.sq_sqrt hv.le - he
  have hz : a^2/4*(Real.sqrt u-1)^2 ≤ (Real.sqrt v-1)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (Real.sqrt u+1)^2 by positivity)
    have hsq : (Real.sqrt v+1)^2 ≤ (2*(Real.sqrt u+1))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_nonneg u]) _
    have ht' := congrArg (· ^2) ht
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (Real.sqrt v-1)), ht']
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hv)
  rw [Real.log_sqrt hv.le] at hl
  linarith [Real.sq_sqrt hv.le]

theorem power_tangent {d : ℝ} (hd : 0 ≤ d) (hg : 0 < γ) (hb : 0 < b) :
    Real.log (1+b*d) + ((b:ℝ)/(γ+b))^2/4 * (Real.sqrt (γ*d)-1)^2 ≤
      Real.log (1+b/γ) + (b:ℝ)/(γ+b)*(γ*d-1) := by
  have hb' : (0:ℝ) < b := hb
  have hn : 0 < γ+(b:ℝ) := by positivity
  have hs := power_gap_scalar (u:=γ*d) (v:=(1+b*d)/(1+b/γ)) (a:=(b:ℝ)/(γ+b))
    (by positivity) (by positivity) (by positivity)
    ((div_le_one hn).mpr (by linarith)) (by field_simp;ring)
  rw [Real.log_div (by positivity) (by positivity)] at hs
  linarith

theorem power_deterministic (F : Matrix κ ι ℂ) (hg : 0 < γ) (hb : 0 < b)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    Real.log (powerDet F (fun _ => b)) + ((b:ℝ)/(γ+b))^2/4 * deviation γ F ≤
      Fintype.card ι * (γ * Real.log (1+b/γ)) := by
  have hD : powerDet F (fun _ => b) = ∏ i, (1+b*lambdas F i) := by
    have hd : diagonal (fun _ : ι => (b:ℂ)) = (b:ℂ) • (1:Mat ι) := by
      ext i j;by_cases hij : i = j <;> simp [hij,one_apply]
    rw [powerDet,powerMatrix,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    exact spec_det _ (posSemidef_self_mul_conjTranspose F) _
  have hx (i) : 0 ≤ lambdas F i := (posSemidef_self_mul_conjTranspose F).eigenvalues_nonneg i
  have hb' : (0:ℝ) < b := hb
  have hs := sum_le_sum (s:=univ) (fun i _ => power_tangent (hx i) hg hb)
  rw [sum_add_distrib,←Finset.mul_sum,sum_add_distrib,←Finset.mul_sum,sum_sub_distrib,
    ←Finset.mul_sum,spectrum_sum,he] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul,hγ,mul_one,sub_self,mul_zero,add_zero] at hs
  rw [hD,Real.log_prod (fun i _ => by have := hx i;positivity),deviation]
  linarith only [hs]

end ManovaMoments
