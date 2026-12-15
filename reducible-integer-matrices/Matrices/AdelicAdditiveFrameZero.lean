module

public import Matrices.AdelicAdditiveFrameInduction

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def frameVolume (K : Type*) [Field K] [NumberField K] (n : ℕ) (I : Set ℝ) :=
  canonicalAdelicHaar K n (centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ I})

theorem frameAverage_zero (K : Type*) [Field K] [NumberField K] (n : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) : FrameBound K n 0 I (frameVolume K n I) := by
  intro f _
  let M : RationalFrame K n 0 := ⟨0,0,Subsingleton.elim _ _⟩
  let X : AdelicFrame K n 0 := 0
  have he (g : AdelicGL K n) : frameSum g f = f X := by
    unfold frameSum
    rw [tsum_eq_single M]
    · exact congrArg f (Subsingleton.elim _ _)
    · exact fun Y h => (h (Subsingleton.elim _ _)).elim
  have hu : frameHaar K n 0 Set.univ = 1 := by
    simp [frameHaar]
  have h : (∫⁻ Z, f Z ∂frameHaar K n 0) = f X := by
    calc
      _ = ∫⁻ _Z, f X ∂frameHaar K n 0 := lintegral_congr fun _ => congrArg f (Subsingleton.elim _ _)
      _ = _ := by rw [lintegral_const,hu,mul_one]
  let S := {g : AdelicGL K n | adelicAdditiveModule g ∈ I}
  have hs : MeasurableSet S := adelicAdditiveModule_measurable hI
  have hw (g : AdelicGL K n) : frameWeight I 0 g * frameSum g f = S.indicator (fun _ => f X) g := by
    by_cases h : adelicAdditiveModule g ∈ I <;> simp [frameWeight,he,S,Set.indicator,h]
  unfold frameAverage
  simp_rw [hw]
  rw [h,lintegral_indicator hs,setLIntegral_const,Measure.restrict_apply hs,Set.inter_comm,
    mul_comm]
  exact le_rfl

end
end Matrices
