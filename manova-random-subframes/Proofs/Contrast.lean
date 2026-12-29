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

def amp (u : Point μ δ) := contrast μ (phase u) (root u)
def lo (u : Point μ δ) := (root u:ℝ) - amp u / (1 + phase u*amp u)
def hi (u : Point μ δ) := (root u:ℝ) + amp u / (1 - phase u*amp u)
def radiusLaw (u : Point μ δ) := (hi u - lo u)/(1+lo u/ratio u)

variable (hd : 0 < δ) (hm : 0 < μ {x | 0 < x})
include hd hm

theorem amp_cont : Continuous (amp (μ:=μ) (δ:=δ)) := by
  let hc := phase_cont hd hm
  let hb := root_real hd hm
  let hq := moment_cont hd hm
  have hc' : Continuous (fun u : Point μ δ => (1+1/(1-phase u*root u))/phase u) := (continuous_const (y := 1) |>.add (continuous_const.div
      (continuous_const.sub (hc.mul hb)) (fun u =>
        (sub_pos.mpr (phase_parameters hd hm u).2.2.2).ne'))).div hc
        (fun u => (phase_parameters hd hm u).1.ne')
  change Continuous (fun u : Point μ δ => 1/((1+1/(1-phase u*root u))/phase u + moment u / root u + phase u * moment u) * moment u)
  refine Continuous.mul ?_ hq
  refine continuous_const.div ((hc'.add (hq.div hb (fun u => ?_))).add (hc.mul hq)) ?_
  · exact (show (0:ℝ) < root u from root_pos hd hm u).ne'
  intro u
  change (1+1/(1-phase u*root u))/phase u + moment u / root u + phase u * moment u ≠ 0
  have hp := (phase_parameters hd hm u).1
  have hk := sub_pos.mpr (phase_parameters hd hm u).2.2.2
  have hs : 0 ≤ moment u := integral_nonneg (fun _ => sq_nonneg _)
  positivity

variable (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b})
include hv

theorem amp_range (u : Point μ δ) :
    phase u * amp u < 1 ∧ 0 < amp u ∧ 0 < lo u ∧ lo u < hi u := by
  obtain ⟨hl,_,_,hp⟩ := phase_parameters hd hm u
  obtain ⟨a,c,ha,h1,h2,_,h3,h4,h5,h6,_⟩ :=
    soft_split hl (root_pos hd hm u) hp (graph_centred hd hm u) (hv _)
  exact ⟨h3,h4,by rw [show lo u = (a:ℝ) from h5.symm];exact ha,
    by rw [show lo u = (a:ℝ) from h5.symm,show hi u = (c:ℝ) from h6.symm];exact h1.trans h2⟩

theorem radius_box :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ u : Point μ δ, radiusLaw u ∈ Set.Icc a R := by
  let _ := graph_compact μ hd
  have ha := amp_cont hd hm
  have hc := (phase_cont hd hm).mul ha
  have hl : Continuous (lo (μ:=μ) (δ:=δ)) := by
    refine (root_real hd hm).sub (ha.div (continuous_const.add hc) ?_)
    intro u
    have := (phase_parameters hd hm u).1
    have := (amp_range hd hm hv u).2.1
    change 1 + phase u * amp u ≠ 0
    positivity
  have hh : Continuous (hi (μ:=μ) (δ:=δ)) :=
    (root_real hd hm).add (ha.div (continuous_const.sub hc) (fun u =>
      (sub_pos.mpr (amp_range hd hm hv u).1).ne'))
  have den (u : Point μ δ) : 0 < (1:ℝ)+lo u/ratio u :=
    add_pos zero_lt_one (div_pos (amp_range hd hm hv u).2.2.1 (parameters hd hm u).1)
  exact bounded_pos ((hh.sub hl).div (continuous_const.add (hl.div ratio_cont
    (fun u => (parameters hd hm u).1.ne'))) (fun u => (den u).ne'))
    (fun u => div_pos (sub_pos.mpr (amp_range hd hm hv u).2.2.2) (den u))

end ManovaMoments.UniformPower
