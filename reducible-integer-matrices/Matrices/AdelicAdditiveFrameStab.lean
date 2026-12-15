module

public import Matrices.AdelicAdditiveFrameSum
public import Matrices.AdelicAdditiveFiniteFibre

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def frameInsert (s : AdelicGL K (n+1)) (v : AdelicVector K a) (Z : AdelicFrame K n a) :
    AdelicFrame K (n+1) (a+1) :=
  Fin.cons (centralizerCol s) (fun j => adelicVectorAction s (Fin.cons (v j) (Z j)))

theorem frameInsert_measurable (s : AdelicGL K (n+1)) :
    Measurable (fun z : AdelicFrame K n a × AdelicVector K a => frameInsert s z.2 z.1) := by
  apply Measurable.of_eval
  intro j
  cases j using Fin.cases with
  | zero => simp only [frameInsert,Fin.cons_zero];exact measurable_const
  | succ j =>
    simp only [frameInsert,Fin.cons_succ]
    apply (adelicVectorAction_continuous s).measurable.comp
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)

theorem frameEval_stab (s : AdelicGL K (n+1)) (u : AdelicVector K n) (Y : AdelicGL K n)
    (q : Fin a → K) (M : RationalFrame K n a) :
    frameEval (s * additiveStabilizer u Y) (extendFrame q M) =
      frameInsert s (adelicDiagonalVector q + u ᵥ* M.val.map (algebraMap K (AdeleRing (𝓞 K) K)))
        (frameEval Y M.val) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [frameInsert,Fin.cons_zero]
    funext i
    change (∑ j, (s * additiveStabilizer u Y).val i j *
      algebraMap K (AdeleRing (𝓞 K) K) (extendFrame q M j 0)) = s.val i 0
    simp [Fin.sum_univ_succ]
    exact additiveStabilizer_first s u Y i
  | succ j =>
    simp only [frameInsert,Fin.cons_succ]
    change (s.val * additiveStabMat u Y.val) *ᵥ adelicDiagonalVector ((extendFrame q M).col j.succ) =
      s.val *ᵥ _
    rw [← mulVec_mulVec]
    apply congrArg s.val.mulVec
    funext i
    cases i using Fin.cases <;>
      simp [Fin.sum_univ_succ,Matrix.mulVec,Matrix.vecMul,Matrix.col,dotProduct,
        adelicDiagonalVector,frameEval,adelicVectorAction]

def frameFibre (s : AdelicGL K (n+1)) (f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞)
    (Z : AdelicFrame K n a) := ∫⁻ v, f (frameInsert s v Z) ∂adelicVectorHaar K a

theorem frameFibre_measurable (s : AdelicGL K (n+1))
    {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (frameFibre s f) :=
  Measurable.lintegral_prod_right (hf.comp (frameInsert_measurable s))

end
end Matrices
