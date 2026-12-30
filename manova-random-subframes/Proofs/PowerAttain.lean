module

public import Proofs.PowerCutRoot
public import Proofs.HarmonicFrame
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

theorem power_error_control (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (ε : ℝ)
    (ok : 0 < ε ∨ ε=0 ∧ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ), Tight γ F →
      powerError μ γ F - (1-γ/(γ+b)*b) ≤ Real.sqrt (K*(subframeLoss γ F/Fintype.card ι)) + ε := by
  obtain ⟨R,hR,ht⟩ : ∃ R : ℝ≥0, 0 < R ∧ (∫ x, capTail R x ∂μ) ≤ ε := by
    rcases ok with hp|⟨rfl,A,hA⟩
    · exact cap_tail hp
    refine ⟨A+1,by positivity,le_of_eq ?_⟩
    rw [←integral_zero ℝ≥0 ℝ]
    refine integral_congr_ae (hA.mono fun x hx => ?_)
    exact Set.indicator_of_notMem (s:=Set.Ioi (A+1)) (not_lt.mpr
      (hx.trans (le_add_of_nonneg_right zero_le_one))) _
  let ν := μ.map (capPower R)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply (cap_meas R) MeasurableSet.univ];simp⟩
  have hm' : 0 < ν {x | 0 < x} := by
    erw [Measure.map_apply (cap_meas R) measurableSet_Ioi]
    apply hm.trans_le
    exact measure_mono fun x hx => lt_min hx hR
  have hr : ∀ᵐ x ∂ν, x ≤ R := by
    erw [ae_iff,Measure.map_apply (cap_meas R) (measurableSet_le measurable_id measurable_const).compl]
    simp [capPower,Set.preimage]
  have hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) ν :=
    upper_nn_integrable hr (by fun_prop (disch := intro x; positivity))
  obtain ⟨C,hC,hu⟩ := UniformPower.upper hd hm' hi 0 le_rfl (.inr ⟨R,hr⟩)
  refine ⟨4*C,by positivity,?_⟩
  intro γ b hg hb hc I J _ _ _ _ _ _ F hf
  have hg1 := hd.trans_le hg.1
  have hg2 := hg.2.trans_lt (show 1-δ < 1 by linarith)
  obtain ⟨c,⟨hc',h⟩,_⟩ := power_root hg1 hg2 hm'
  have hu' := hu _ _ hg hc' h _ _ F hf.pos hf.aspect_real (unit_rt F hf.2)
  rw [add_zero] at hu'
  have hl := power_squared hg1 hg2 hc' h hi F hf
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 4))
  rw [←mul_assoc] at hl'
  have hl'' := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hl'))
  have hb' := (cap_root hg1 hg2 hb hc hc' h).trans ht
  have hcut : powerError μ γ F ≤ powerError ν γ F := cap_error R F
  linarith only [hb',hl'',hcut]

end ManovaMoments
