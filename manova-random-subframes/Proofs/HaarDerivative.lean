module

public import Proofs.HaarGroup
public import Mathlib.Analysis.Calculus.ParametricIntegral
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

theorem integrable {f : Rot E → ℝ} (hf : Continuous f) : Integrable f (law E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem invariant_derivative (f g : ℝ → Rot E → ℝ) (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ t T, HasDerivAt (fun s => f s T) (g t T) t)
    (hi : ∀ t, (∫ T, f t T ∂law E) = ∫ T, f 0 T ∂law E) :
    (∫ T, g 0 T ∂law E) = 0 := by
  obtain ⟨L,hL⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod (isCompact_univ (X:=Rot E))).bddAbove_image
    (f:=fun z : ℝ × Rot E => ‖g z.1 z.2‖)
    hg.norm.continuousOn
  have hh : HasDerivAt (fun t => ∫ T, f t T ∂law E) (∫ T, g 0 T ∂law E) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=law E) (F:=f) (F':=g)
      (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
      (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (integrable (hf 0)) ?_ ?_
      (integrable_const L) ?_).2
    · exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun T t ht => hL ⟨(t,T),⟨ht,Set.mem_univ _⟩,rfl⟩
    exact Eventually.of_forall fun T t _ => hd t T
  have he : (fun t => ∫ T, f t T ∂law E) = (fun _ : ℝ => ∫ T, f 0 T ∂law E) := funext hi
  rw [he] at hh
  exact hh.unique (hasDerivAt_const _ _)

end Haar

end ManovaMoments
