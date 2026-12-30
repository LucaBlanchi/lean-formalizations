module

public import Proofs.Definitions
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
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

abbrev Rot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  unitary (E →L[ℝ] E)

def act (T : Rot E) (x : E) := T.val x

theorem norm_act (T : Rot E) (x : E) : ‖act T x‖ = ‖x‖ := Unitary.norm_map T x
theorem inner_act (T : Rot E) (x y : E) : ⟪act T x,act T y⟫ = ⟪x,y⟫ :=
  Unitary.inner_map_map T x y

theorem act_mul (S T : Rot E) (x : E) : act (S*T) x = act S (act T x) := rfl
theorem act_one (x : E) : act (1:Rot E) x = x := rfl
theorem act_inv (T : Rot E) (x : E) : act T⁻¹ (act T x) = x := by rw [←act_mul,inv_mul_cancel,act_one]
theorem act_cancel (T : Rot E) (x : E) : act T (act T⁻¹ x) = x := by rw [←act_mul,mul_inv_cancel,act_one]

theorem act_adj (T : Rot E) (x y : E) : ⟪act T x,y⟫ = ⟪x,act T⁻¹ y⟫ := by
  rw [←inner_act T x (act T⁻¹ y),act_cancel]

theorem continuous_act (x : E) : Continuous (fun T : Rot E => act T x) :=
  continuous_subtype_val.clm_apply continuous_const

scoped instance compact : CompactSpace (Rot E) := by
  change CompactSpace ((unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)))
  rw [←isCompact_iff_compactSpace]
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:E →L[ℝ] E) 1) isClosed_unitary
  intro T hT
  rw [Metric.mem_closedBall,dist_zero_right]
  exact T.opNorm_le_bound zero_le_one fun x => (norm_act (⟨T,hT⟩:Rot E) x).le.trans
    (by rw [one_mul])

scoped instance measurable : MeasurableSpace (Rot E) := borel _
scoped instance borelSpace : BorelSpace (Rot E) := ⟨rfl⟩

def law (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Measure (Rot E) := Measure.haarMeasure ⊤

scoped instance haar : Measure.IsHaarMeasure (law E) := by unfold law;infer_instance
scoped instance prob : IsProbabilityMeasure (law E) := by
  constructor
  simpa [law] using Measure.haarMeasure_self (K₀:=(⊤ : TopologicalSpace.PositiveCompacts (Rot E)))

end Haar

end ManovaMoments
