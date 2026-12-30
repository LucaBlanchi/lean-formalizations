module

public import Proofs.PowerCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

open MeasureTheory
open scoped NNReal
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s γ δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

open Filter Topology

def capTail (R : ℝ≥0) := (Set.Ioi R).indicator (fun _ => (1:ℝ))

theorem cap_tail {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ≥0, 0 < R ∧ (∫ x, capTail R x ∂μ) ≤ ε := by
  let r (n : ℕ) := (n:ℝ≥0)+1
  let bound := fun _ : ℝ≥0 => (1:ℝ)
  have hi : Integrable bound μ := integrable_const _
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n => capTail (r n))
    (f:=fun _ => 0) (fun x => ‖bound x‖) (fun _ => (hi.indicator measurableSet_Ioi).aestronglyMeasurable)
    hi.norm (fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    (Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt x
      exact (eventually_ge_atTop N).mono fun n hn =>
        (Set.indicator_of_notMem (s:=Set.Ioi (r n)) (a:=x) (not_lt.mpr
          (hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))) bound).symm)
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨r n,by unfold r;positivity,le_of_lt hn⟩

theorem cap_root {R c : ℝ≥0} (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hc' : 0 < c) (hd : ∫ t, centred (γ/(γ+c)) c t ∂μ.map (capPower R) = 0) :
    γ/(γ+b)*b - γ/(γ+c)*c ≤ ∫ x, capTail R x ∂μ := by
  let ν := μ.map (capPower R)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply (cap_meas R) MeasurableSet.univ];simp⟩
  let y := γ/(γ+b)*b
  let z := γ/(γ+c)*c
  have hy : y < γ := (root_parameters hg hg' hb rfl).2.2.1
  have hz : z < γ := (root_parameters hg hg' hc' rfl).2.2.1
  have h1 : (∫ x, proxy γ y x ∂μ) = y := (proxy_centred hg hg' hb rfl).mpr hc
  have h2 : (∫ x, proxy γ z x ∂ν) = z := (proxy_centred hg hg' hc' rfl).mpr hd
  have hi := proxy_integrable (μ:=ν) hg hg' hz.le
  rw [integral_map (cap_meas R).aemeasurable hi.aestronglyMeasurable] at h2
  by_cases h : z ≤ y
  · have hh : (∫ x, proxy γ y x - proxy γ z (capPower R x) ∂μ) ≤ ∫ x, capTail R x ∂μ := by
      apply integral_mono ((proxy_integrable hg hg' hy.le).sub (hi.comp_measurable (cap_meas R)))
        ((integrable_const _).indicator measurableSet_Ioi)
      intro x
      change proxy γ y x - proxy γ z (min x R) ≤ capTail R x
      by_cases hx : x ≤ R
      · rw [capTail,Set.indicator_of_notMem (s:=Set.Ioi R) (not_lt.mpr hx),min_eq_left hx,sub_nonpos]
        rw [proxy,proxy,div_le_div_iff₀ (proxy_den hg hg' hy.le x) (proxy_den hg hg' hz.le x)]
        have hv := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hg'.le))
          hg.le) (show (0:ℝ) ≤ x from x.2)
        linarith only [hv]
      rw [capTail,Set.indicator_of_mem (s:=Set.Ioi R) (lt_of_not_ge hx)]
      exact (sub_le_self _ (proxy_bounded hg hg' hz.le _).1).trans
        ((le_abs_self _).trans (proxy_bounded hg hg' hy.le _).2)
    erw [integral_sub (proxy_integrable hg hg' hy.le) (hi.comp_measurable (cap_meas R)),h1] at hh
    change y - (∫ x, proxy γ z (capPower R x) ∂μ) ≤ _ at hh
    rwa [h2] at hh
  exact (sub_nonpos.mpr (le_of_not_ge h)).trans (integral_nonneg fun x =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _)

end ManovaMoments
