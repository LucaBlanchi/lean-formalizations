module
public import Proofs.GraphData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments.UniformPower
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}
open Filter Topology
variable (hd : 0 < δ) (hm : 0 < μ {x | 0 < x})
include hd hm

theorem common_limit (A : ℝ≥0) :
    ∃ B : ℝ≥0, 1 ≤ B ∧ A ≤ B ∧ ∀ u : Point μ δ, root u < B := by
  let _ := graph_compact μ hd
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image (root_cont hd hm).continuousOn
  exact ⟨max A B + 1,le_add_of_nonneg_left (by positivity),
    (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one),fun u =>
    lt_add_of_le_of_pos ((hB ⟨u,Set.mem_univ _,rfl⟩).trans (le_max_right ..)) zero_lt_one⟩

omit hd hm in
theorem tail_cont {R : ℝ≥0} (hr : 1 ≤ R) (hh : 0 < h) (hhb : h*b < 1) :
    Continuous (tailLoss h b R) := by
  have hu : Continuous (tilt h b) := by unfold tilt;fun_prop
  have hv : Continuous (endpoint h b R) := by
    exact Continuous.div (by fun_prop) (continuous_const.mul hu) (fun x =>
      (mul_pos (show (0:ℝ) < R from zero_lt_one.trans_le hr) (tilt_pos hh hhb x)).ne')
  exact (continuous_const.max ((hu.log (fun x => (tilt_pos hh hhb x).ne')).sub
    continuous_const)).add ((continuous_const.max (hv.sub continuous_const)).div_const _)

theorem tail_box (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ (∀ u : Point μ δ, root u < R) ∧
      ∀ u : Point μ δ, (∫ x, tailLoss (phase u) (root u) R x ∂μ) ≤ ε := by
  let _ := graph_compact μ hd
  obtain ⟨b,_,hb,_,hb'⟩ := bounded_pos (phase_cont hd hm) (fun u => (phase_parameters hd hm u).1)
  obtain ⟨B,hB,_,hB'⟩ := common_limit hd hm 0
  let r (n : ℕ) := (n:ℝ≥0)+B
  have hr (n) : 1 ≤ r n := hB.trans (le_add_of_nonneg_left (by positivity))
  have hr' (u : Point μ δ) (n) : root u < r n :=
    (hB' u).trans_le (le_add_of_nonneg_left (by positivity))
  let bound (x : ℝ≥0) := Real.log (1+x)+(1/b)/b
  have hint : Integrable bound μ := hi.add (integrable_const _)
  let f (n : ℕ) := (Set.Ioi (r n)).indicator bound
  have fi (n) : Integrable (f n) μ := hint.indicator measurableSet_Ioi
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=f)
    (f:=fun _ => 0) (fun x => ‖bound x‖) (fun n => (fi n).aestronglyMeasurable) hint.norm
    (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    (Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt x
      exact (eventually_ge_atTop N).mono fun n hn =>
        (Set.indicator_of_notMem (s:=Set.Ioi (r n)) (a:=x) (not_lt.mpr
          (hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right B.2)))) bound).symm)
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨_,hr n,fun u => hr' u n,fun u => ?_⟩
  obtain ⟨hl,hh,_,hhb⟩ := phase_parameters hd hm u
  have e (x : ℝ≥0) : ‖tailLoss (phase u) (root u) (r n) x‖ ≤ f n x := by
    by_cases h : x ≤ r n
    · simp [tail_low hl hhb (zero_lt_one.trans_le (hr n)) h,f,not_lt.mpr h]
    rw [show f n x = bound x from Set.indicator_of_mem (lt_of_not_ge h) _]
    refine (tail_loss_bound hl hh hhb (hr n) (hr' u n) x).trans
      (add_le_add le_rfl ?_)
    have := (hb' u).1
    gcongr
  exact (integral_mono ((fi n).mono' (tail_cont (hr n) hl hhb).aestronglyMeasurable
    (Eventually.of_forall e)) (fi n) (fun x => (le_abs_self _).trans (e x))).trans (le_of_lt hn)

end ManovaMoments.UniformPower
