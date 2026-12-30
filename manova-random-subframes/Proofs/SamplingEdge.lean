module

public import Proofs.SamplingRIP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

open MeasureTheory

def leftEdge (γ p : ℝ) := (arcMid γ p-radius γ p)/γ
def rightEdge (γ p : ℝ) := if 1<p+γ then 1/γ else (arcMid γ p+radius γ p)/γ
def threshold (γ p : ℝ) := max (1-leftEdge γ p) (rightEdge γ p-1)

variable (hi : Interior γ p)
include hi

theorem positive_weight {x : ℝ} (hx : x ∈ bulk γ p) : 0 < weight γ p x := by
  obtain ⟨hl,hr⟩ := hi.bounds hx
  have hh : 0 < radius γ p ^ 2 - (arcMid γ p-x)^2 := by
    rw [sq_sub_sq]
    exact mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  exact div_pos (Real.sqrt_pos.mpr hh) (mul_pos hl (sub_pos.mpr hr))

theorem positive_integral (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {a b : ℝ} (hab : a<b) (hs : Set.Ioo a b ⊆ bulk γ p)
    (hp : ∀ x ∈ Set.Ioo a b, 0 < f (x/γ)) :
    0 < sigmaLaw γ p (fun x => f (x/γ)) := by
  have hc : ContinuousOn (fun x => f (x/γ)) (Set.Icc (0:ℝ) 1) :=
    (hf.comp (continuous_id.div_const γ)).continuousOn
  have hh : 0 < ∫ x in bulk γ p, weight γ p x*f (x/γ) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hi.integrable hc)).mpr
    · apply ((Measure.measure_Ioo_pos MeasureTheory.volume).mpr hab).trans_le
      apply measure_mono
      exact fun x hx => ⟨(mul_pos (positive_weight hi (hs hx)) (hp x hx)).ne',hs hx⟩
    filter_upwards [ae_restrict_mem (show MeasurableSet (bulk γ p) from measurableSet_Ioo)] with x hx
    exact mul_nonneg (positive_weight hi hx).le (hn _)
  rw [sigmaLaw]
  apply div_pos _ hi.hp
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (le_max_right ..) (hn _))
    (mul_nonneg (le_max_right ..) (hn _))) (div_pos hh (by positivity))

theorem low_positive {v : ℝ} (hv : leftEdge γ p < v) :
    0 < sigmaLaw γ p (fun x => hinge v (x/γ)) := by
  have hv' := (div_lt_iff₀ hi.hg).mp hv
  have he : arcMid γ p-radius γ p < arcMid γ p+radius γ p := by linarith [hi.r_pos]
  exact positive_integral hi (f:=hinge v) (by unfold hinge;fun_prop) (fun _ => le_max_right ..)
    (lt_min he hv') (fun _ hx => ⟨hx.1,(lt_min_iff.mp hx.2).1⟩) (fun x hx =>
      lt_max_of_lt_left (sub_pos.mpr ((div_lt_iff₀ hi.hg).mpr (lt_min_iff.mp hx.2).2)))

theorem high_positive {v : ℝ} (hv : v < rightEdge γ p) :
    0 < sigmaLaw γ p (fun x => rise v (x/γ)) := by
  unfold rightEdge at hv
  split at hv
  next h =>
    have hh : 0 ≤ ∫ x in bulk γ p, weight γ p x*rise v (x/γ) :=
      setIntegral_nonneg measurableSet_Ioo fun x hx =>
        mul_nonneg (positive_weight hi hx).le (le_max_right ..)
    rw [sigmaLaw]
    apply div_pos _ hi.hp
    apply add_pos_of_pos_of_nonneg _ (div_nonneg hh (by positivity))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (le_max_right ..) (le_max_right ..))
      (mul_pos (lt_max_of_lt_left (sub_pos.mpr h)) (lt_max_of_lt_left (sub_pos.mpr hv)))
  have hv' := (lt_div_iff₀ hi.hg).mp hv
  have he : arcMid γ p-radius γ p < arcMid γ p+radius γ p := by linarith [hi.r_pos]
  exact positive_integral hi (f:=rise v) (by unfold rise;fun_prop) (fun _ => le_max_right ..)
    (max_lt he hv') (fun _ hx => ⟨(max_lt_iff.mp hx.1).1,hx.2⟩) (fun x hx =>
      lt_max_of_lt_left (sub_pos.mpr ((lt_div_iff₀ hi.hg).mpr (max_lt_iff.mp hx.1).2)))

end Sampling

end ManovaMoments
