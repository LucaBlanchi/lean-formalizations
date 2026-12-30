module

public import Proofs.FailureData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Failure
open Filter Topology MeasureTheory
open scoped NNReal
open scoped ENNReal

def level (u : Bool) : ℝ≥0 := if u then 1000000000000 else 1
def root : ℝ≥0 := 1001/998

theorem level_cast (u : Bool) : (level u:ℂ) = (value u:ℂ) := by
  cases u <;> norm_num [level,value,high]

def prob (u : Bool) : ℝ≥0 := if u then 998000000001999/997999999999002000 else
    997001999999000001/997999999999002000

theorem prob_cast (u : Bool) : (prob u:ℝ) = (likelihood u:ℝ)/total := by
  cases u <;> norm_num [prob,likelihood,num,total]

def coin : Measure Bool := (prob false:ℝ≥0∞) • Measure.dirac false +
    (prob true:ℝ≥0∞) • Measure.dirac true

instance coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp [coin,←ENNReal.coe_add]
  norm_num [prob]

theorem coin_mass (b : Bool) : coin {b} = (prob b:ℝ≥0∞) := by
  cases b <;> simp [coin]

theorem coin_meas : Measurable level := measurable_of_countable level

def law := coin.map level

instance law_prob : IsProbabilityMeasure law := by
  constructor
  rw [law,Measure.map_apply coin_meas MeasurableSet.univ]
  exact measure_univ

theorem law_spec (s : Set ℝ≥0) (hs : MeasurableSet s) : law s = (prob false:ℝ≥0∞) * s.indicator 1 (level false) +
    (prob true:ℝ≥0∞) * s.indicator 1 (level true) := by
  rw [law,Measure.map_apply coin_meas hs]
  simp [coin,Set.indicator]
  rfl

theorem law_center :
    (∫ x, centred ((1/2)/(1/2+root)) root x ∂law) = 0 := by
  have hi := centred_integrable (μ:=law) (b:=root) (h:=(1/2)/(1/2+root))
    (by norm_num [root]) (by norm_num [root])
  rw [law,integral_map coin_meas.aemeasurable hi.aestronglyMeasurable,
    integral_fintype (f:=fun u => centred ((1/2)/(1/2+root)) root (level u)) (hi.comp_measurable coin_meas), Fintype.sum_bool]
  norm_num [Measure.real,coin_mass,prob,level,root,centred,tilt]

end Failure

end ManovaMoments
