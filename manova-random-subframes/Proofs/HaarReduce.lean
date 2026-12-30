module

public import Proofs.HaarTail
public import Proofs.HaarSplit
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

theorem mass_mono {S D : Set (Rot E)} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (h : S ⊆ D) : mass S ≤ mass D := by
  refine integral_mono (integrable_weight S hS) (integrable_weight D hD) ?_
  intro T
  by_cases ht : T ∈ S
  · rw [weight,weight,Set.indicator_of_mem ht,Set.indicator_of_mem (h ht)]
  rw [weight,weight,Set.indicator_of_notMem ht,Set.indicator];split <;> norm_num

variable {g h K : ℝ} {l : ℕ}

theorem reduce (hL : 0 < L) (hg : 0 < g) (hh : h ≤ 1) (hd : 0 < d) (hd' : d < 1)
    (hc : d ≤ L^2*g*(1-h*(1-d))) (hη : 0 ≤ η) (he : η < 1) (hk : 0 ≤ K)
    (hu : ‖u‖=1) (hu' : u ∈ A)
    (hm : (finrank ℝ B:ℝ)+2*l ≤ (d-η)*finrank ℝ E)
    (ih : ∀ (C D : Submodule ℝ (rest u)) (w : rest u), ‖w‖=1 → w ∈ C →
      finrank ℝ C ≤ finrank ℝ B → finrank ℝ D+1 ≤ finrank ℝ A →
      mass (fail C D w L h) ≤ K) :
    mass (fail A B u L g) ≤ (1-η)^l + K := by
  by_cases hb : B=⊥
  · rw [hb,fail_target hL hg hu,mass_empty]
    exact add_nonneg (pow_nonneg (sub_nonneg.mpr he.le) _) hk
  have hn : 0 < (finrank ℝ E:ℝ) := by
    rw [←rest_dim hu];positivity
  refine le_trans (reduce_mass (fail_meas ..) (fun U : Rot (rest u) => lift (rest u) U⁻¹)
    ((continuous_lift _).comp continuous_inv) hk B u d ?_)
    (add_le_add_left (cap_bound B hu hn hd hd'.le hη he hm) _)
  intro T hT
  obtain ⟨w,hw,hw',ha⟩ := aligned (target_ne T hu hb hT hd') (along_mem T u B)
  have hc' : Continuous (fun U : Rot (rest u) => T*lift (rest u) U⁻¹) :=
    continuous_const.mul ((continuous_lift _).comp continuous_inv)
  refine le_trans (mass_mono (hc'.measurable (fail_meas A B u L g)) (fail_meas ..) ?_)
    (ih _ _ w hw' hw (Submodule.finrank_map_le _ _) (cut_rank hu hu'))
  exact fun U => split_fail T hu U w ha hT hd' hL hg hh hd hc


end Haar

end ManovaMoments
