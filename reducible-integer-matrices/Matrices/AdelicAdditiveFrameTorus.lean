module

public import Matrices.AdelicAdditiveFrameStab

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

instance frame_countable : Countable (RationalFrame K n a) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hM : Countable (Matrix (Fin n) (Fin a) K) := inferInstanceAs (Countable (Fin n → Fin a → K))
  exact Subtype.val_injective.countable

theorem frameSum_measurable {f : AdelicFrame K n a → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun g => frameSum g f) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  exact Measurable.tsum (fun M => hf.comp (frameEval_measurable M.val))

theorem frameExtended_measurable (b : Fin (n+1)) {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun g => frameExtended b g f) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  exact (Measurable.tsum (fun Y => Measurable.tsum (fun q =>
    hf.comp (frameEval_measurable (extendFrame q Y))))).indicator (frameRegion_measurable K b)

theorem frameInsert_fixed_measurable (s : AdelicGL K (n+1)) (Z : AdelicFrame K n a)
    {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun v => f (frameInsert s v Z)) := by
  let j (v : AdelicVector K a) : AdelicFrame K n a × AdelicVector K a := (Z,v)
  have hj : Measurable j := measurable_const.prodMk measurable_id'
  have h := (frameInsert_measurable (a:=a) s).comp hj
  have hh := hf.comp h
  exact hh

set_option maxHeartbeats 350000 in
theorem frame_torus (s : AdelicGL K (n+1)) (Y : AdelicGL K n)
    {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in adelicVectorCell K n, ∑' M : RationalFrame K n a, ∑' q : Fin a → K,
      f (frameEval (s * additiveStabilizer u Y) (extendFrame q M)) ∂adelicVectorHaar K n) =
      frameSum Y (frameFibre s f) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hu : Measurable (fun u : AdelicVector K n => s * additiveStabilizer u Y) :=
    measurable_const.mul (additiveStabilizer_measurable.comp
      (measurable_id'.prodMk measurable_const))
  rw [lintegral_tsum]
  · unfold frameSum
    apply tsum_congr
    intro M
    have hh := frameInsert_fixed_measurable s (frameEval Y M.val) hf
    simp_rw [frameEval_stab]
    exact adelic_torus_vecMul M.val M.property hh
  · intro M
    exact (Measurable.tsum fun q =>
      hf.comp ((frameEval_measurable (extendFrame q M)).comp hu)).aemeasurable

end
end Matrices
