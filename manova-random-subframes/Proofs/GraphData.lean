module
public import Proofs.RootGraph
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

theorem phase_parameters (u : Point μ δ) :
    0 < phase u ∧ phase u ≤ 1 ∧ phase u*root u < ratio u ∧ phase u*root u < 1 :=
  root_parameters (parameters hd hm u).1 (parameters hd hm u).2.1 (root_pos hd hm u) rfl

theorem graph_centred (u : Point μ δ) :
    ∫ t, centred (phase u) (root u) t ∂μ = 0 := by
  obtain ⟨hg,hg',hy,h⟩ := parameters hd hm u
  apply (proxy_centred hg hg' (root_pos hd hm u) rfl).mp
  have he : ratio u/(ratio u+(root u:ℝ))*root u = value u := by
    unfold root
    rw [Real.coe_toNNReal _ (div_pos (mul_pos hg hy) (sub_pos.mpr h)).le]
    have hn := sub_pos.mpr h
    field_simp;ring
  rw [he]
  exact u.property.2

theorem root_real : Continuous (fun u : Point μ δ => (root u:ℝ)) :=
  NNReal.continuous_coe.comp (root_cont hd hm)

theorem function_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ u : Point μ δ, ∀ x, |centred (phase u) (root u) x| ≤ B := by
  let _ := graph_compact μ hd
  let K (u : Point μ δ) := (1+1/(1-phase u*root u))/phase u
  have hc : Continuous K := by
    have hh := phase_cont hd hm
    exact (continuous_const.add (continuous_const.div
      (continuous_const.sub (hh.mul (root_real hd hm))) (fun u =>
        (sub_pos.mpr (phase_parameters hd hm u).2.2.2).ne'))).div hh
        (fun u => (phase_parameters hd hm u).1.ne')
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right ..),fun u x =>
    le_trans ?_ ((hB ⟨u,Set.mem_univ _,rfl⟩).trans (le_max_left ..))⟩
  obtain ⟨hl,_,_,hp⟩ := phase_parameters hd hm u
  have ht := one_div_le_one_div_of_le (sub_pos.mpr hp) (tilt_lower hl.le x)
  change |centred (phase u) (root u) x| ≤ K u
  unfold K
  rw [centred_identity hl hp,abs_div,abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  have h0 := one_div_pos.mpr (tilt_pos hl hp x)
  rw [abs_le]
  constructor <;> linarith

def moment (u : Point μ δ) := ∫ x, centred (phase u) (root u) x^2 ∂μ

theorem moment_cont : Continuous (moment (μ:=μ) (δ:=δ)) := by
  obtain ⟨B,hB,hz⟩ := function_bound hd hm
  rw [← continuousOn_univ]
  refine continuousOn_of_dominated (bound:=fun _ => B^2)
    (fun u _ => ?_) (fun u _ => Filter.Eventually.of_forall fun x => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
  · obtain ⟨hl,_,_,hp⟩ := phase_parameters hd hm u
    exact (centred_integrable (μ:=μ) hl hp).aestronglyMeasurable.pow _
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz u x) _
  apply Continuous.continuousOn
  have hc := continuous_const (y := (x:ℝ)) |>.sub (root_real hd hm)
  exact (hc.div (continuous_const.add ((phase_cont hd hm).mul hc)) (fun u =>
    (tilt_pos (phase_parameters hd hm u).1 (phase_parameters hd hm u).2.2.2 x).ne')).pow _

end ManovaMoments.UniformPower
