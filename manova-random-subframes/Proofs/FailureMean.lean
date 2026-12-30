module

public import Proofs.FailureLaw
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
theorem prod8_eq (f : Col → ℤ) : prod8 f = ∏ i, f i := by
  simp [prod8,Fin.prod_univ_succ,Col,mul_assoc]

theorem mass (b : Bits Col) :
    (Measure.pi (fun _ : Col => coin)).real {b} = (massInt b:ℝ)/total^8 := by
  rw [Measure.real,Measure.pi_singleton]
  simp [coin_mass,prob_cast,prod_div_distrib,massInt,prod8_eq,Col]

theorem pi_mean (f : (Col → ℝ≥0) → ℝ)
    (hi : Integrable f (Measure.pi (fun _ : Col => law))) :
    (∫ x, f x ∂Measure.pi (fun _ : Col => law)) =
      ∑ b : Bits Col, ((massInt b:ℝ)/total^8) * f (fun i => level (b i)) := by
  let Y := fun (b : Bits Col) (i : Col) => level (b i)
  have hm : Measurable Y := Measurable.of_eval fun i => coin_meas.comp (measurable_pi_apply i)
  have he : (Measure.pi (fun _ : Col => coin)).map Y = Measure.pi (fun _ : Col => law) :=
    Measure.pi_map_pi (μ:=fun _ : Col => coin) (f:=fun _ => level)
      (fun _ => coin_meas.aemeasurable)
  rw [←he] at hi ⊢
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable,
    integral_fintype (f:=fun b => f (Y b)) (hi.comp_measurable hm)]
  simp [mass,Y]

end Failure

end ManovaMoments
