module

public import Proofs.HaarGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

scoped instance right : Measure.IsMulRightInvariant (law E) := by
  constructor;intro T
  have : IsProbabilityMeasure ((law E).map (fun x => x*T)) := by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def weight (S : Set (Rot E)) (T : Rot E) := S.indicator (fun _ => (1:ℝ)) T
def mass (S : Set (Rot E)) := ∫ T, weight S T ∂law E

theorem weight_le (S : Set (Rot E)) (T : Rot E) : weight S T ≤ 1 := by
  rw [weight,Set.indicator]
  split <;> norm_num

theorem integrable_weight (S : Set (Rot E)) (h : MeasurableSet S) :
    Integrable (weight S) (law E) := (integrable_const 1).indicator h

theorem mass_bound {S : Set (Rot E)} (hS : MeasurableSet S) :
    mass S ≤ 1 := by
  simpa [mass] using integral_mono (integrable_weight S hS) (integrable_const (1:ℝ))
    (weight_le S)

theorem mass_average {S : Set (Rot E)} (hS : MeasurableSet S) (R : Rot D → Rot E)
    (hR : Continuous R) :
    mass S = ∫ T, (∫ U, weight S (T*R U) ∂law D) ∂law E := by
  have hh : MeasurableSet {z : Rot E × Rot D | z.1*R z.2 ∈ S} :=
    (continuous_fst.mul (hR.comp continuous_snd)).measurable hS
  have hv : Integrable (Function.uncurry (fun T U => weight S (T*R U))) ((law E).prod (law D)) := by
    exact (integrable_const (1:ℝ)).indicator hh
  rw [integral_integral_swap hv]
  have hb (U : Rot D) : (∫ T, weight S (T*R U) ∂law E) = mass S :=
    integral_mul_right_eq_self _ _
  simp_rw [hb]
  simp [mass]

end Haar

end ManovaMoments
