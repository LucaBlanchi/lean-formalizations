module

public import Proofs.TailComparison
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
open Filter Topology

theorem tail_loss_bound (hh : 0 < h) (hh' : h ≤ 1) (hhb : h*b < 1)
    {R : ℝ≥0} (hr : 1 ≤ R) (hbr : b < R) (x : ℝ≥0) :
    ‖tailLoss h b R x‖ ≤ Real.log (1+x)+(1/h)/h := by
  have hn := tilt_pos hh hhb x
  have hb : (0:ℝ) ≤ b := b.2
  have hx : (0:ℝ) ≤ x := x.2
  have hR : (1:ℝ) ≤ R := hr
  have h₀ : (0:ℝ) < R := zero_lt_one.trans_le hR
  have hv : 1 ≤ tilt h b R := le_add_of_nonneg_right (mul_nonneg hh.le (sub_nonneg.mpr hbr.le))
  have hu : tilt h b x ≤ 1+x := by
    unfold tilt
    linarith [mul_nonneg hh.le hb,mul_le_of_le_one_left hx hh']
  have hl := Real.log_nonneg (show 1 ≤ 1+(x:ℝ) by linarith)
  have he : endpoint h b R x-1 ≤ 1/h := by
    rw [endpoint,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have he1 : tilt h b R ≤ 1+h*R := by unfold tilt;linarith [mul_nonneg hh.le hb]
    have he2 : h*x ≤ tilt h b x := by unfold tilt;linarith
    calc
      _ ≤ (x:ℝ)*(1+h*R) := mul_le_mul_of_nonneg_left he1 hx
      _ ≤ (x:ℝ)*(R+h*R) := by gcongr
      _ = (1/h+1)*(R*(h*x)) := by field_simp
      _ ≤ _ := by gcongr
  rw [tailLoss,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact add_le_add (max_le hl (by linarith [Real.log_le_log hn hu,Real.log_nonneg hv]))
    (div_le_div_of_nonneg_right (max_le (by positivity) he) hh.le)

theorem tail_threshold (hh : 0 < h) (hh' : h ≤ 1) (hhb : h*b < 1)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ b < R ∧ Continuous (tailLoss h b R) ∧ Integrable (tailLoss h b R) μ ∧
      (∫ x, tailLoss h b R x ∂μ) < ε := by
  let r (n : ℕ) := (n:ℝ≥0)+b+1
  have hr (n) : 1 ≤ r n := le_add_of_nonneg_left (by positivity)
  have hr' (n) : b < r n := lt_add_of_le_of_pos (le_add_of_nonneg_left (by positivity)) zero_lt_one
  have hc (n) : Continuous (tailLoss h b (r n)) := by
    have hu : Continuous (tilt h b) := by unfold tilt;fun_prop
    have hv : Continuous (endpoint h b (r n)) := by
      exact Continuous.div (by fun_prop) (continuous_const.mul hu) (fun x =>
        (mul_pos (show (0:ℝ) < r n from zero_lt_one.trans_le (hr n)) (tilt_pos hh hhb x)).ne')
    exact (continuous_const.max ((hu.log (fun x => (tilt_pos hh hhb x).ne')).sub
      continuous_const)).add ((continuous_const.max (hv.sub continuous_const)).div_const _)
  let bound (x : ℝ≥0) := Real.log (1+x)+(1/h)/h
  have hi' : Integrable bound μ := hi.add (integrable_const _)
  have h0 (n) : ∀ᵐ x ∂μ, ‖tailLoss h b (r n) x‖ ≤ bound x :=
    Filter.Eventually.of_forall (tail_loss_bound hh hh' hhb (hr n) (hr' n))
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n => tailLoss h b (r n))
    (f:=fun _ => 0) bound (fun n => (hc n).aestronglyMeasurable) hi' h0
    (Filter.Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt x
      exact (eventually_ge_atTop N).mono fun n hn =>
        (tail_low hh hhb (zero_lt_one.trans_le (hr n)) (x:=x) (hN.le.trans
          ((Nat.cast_le.mpr hn).trans ((le_add_of_nonneg_right (by positivity)).trans
            (le_add_of_nonneg_right zero_le_one))))).symm)
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨_,hr n,hr' n,hc n,hi'.mono' (hc n).aestronglyMeasurable (h0 n),hn⟩

end ManovaMoments
