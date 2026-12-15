module

public import Matrices.AdelicAdditiveFrameReduction
public import Matrices.CentralizerSquare

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

abbrev AdelicFrame (K : Type*) [Field K] [NumberField K] (n a : ℕ) :=
  Fin a → AdelicVector K n

def frameEval (g : AdelicGL K n) (M : Matrix (Fin n) (Fin a) K) : AdelicFrame K n a :=
  fun j => adelicVectorAction g (adelicDiagonalVector (M.col j))

theorem frameEval_measurable (M : Matrix (Fin n) (Fin a) K) :
    Measurable (fun g : AdelicGL K n => frameEval g M) := by
  apply Measurable.of_eval
  intro j
  exact (Units.continuous_val.matrix_mulVec (continuous_const
    (y:=adelicDiagonalVector (M.col j)))).measurable

theorem frameEval_principal (g : AdelicGL K n) (A : GL (Fin n) K)
    (M : Matrix (Fin n) (Fin a) K) :
    frameEval (g * principalGLMap (𝓞 K) K n A) M = frameEval g (A.val * M) := by
  funext j
  change (g.val * A.val.map (algebraMap K (AdeleRing (𝓞 K) K))) *ᵥ
    adelicDiagonalVector (M.col j) = g.val *ᵥ adelicDiagonalVector ((A.val*M).col j)
  rw [← mulVec_mulVec,Matrix.col_mul_eq_mulVec_col]
  exact congrArg (g.val *ᵥ ·)
    (funext fun i => ((algebraMap K (AdeleRing (𝓞 K) K)).map_mulVec A.val (M.col j) i).symm)

def frameSum (g : AdelicGL K n) (f : AdelicFrame K n a → ℝ≥0∞) :=
  ∑' M : RationalFrame K n a, f (frameEval g M.val)

def frameExtended (b : Fin (n+1)) (g : AdelicGL K (n+1))
    (f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞) :=
  (frameRegion K b).indicator (fun h => ∑' Y : RationalFrame K n a,
    ∑' q : Fin a → K, f (frameEval h (extendFrame q Y))) g

theorem frameSum_le (b : Fin (n+1)) (hb : 0 ≠ b) (g : AdelicGL K (n+1))
    (f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞) :
    frameSum g f ≤ ∑' A : GL (Fin (n+1)) K, frameExtended b (g * principalGLMap (𝓞 K) K (n+1) A) f := by
  choose A hA hR using fun M : RationalFrame K (n+1) (a+1) => frameRegion_first b hb g _ M.first_ne_zero
  choose Y q hq using fun M : RationalFrame K (n+1) (a+1) => M.split (A M) (hA M)
  let H := GL (Fin (n+1)) K × RationalFrame K n a × (Fin a → K)
  let enc : RationalFrame K (n+1) (a+1) → H := fun M => (A M,Y M,q M)
  let wt (p : H) := (frameRegion K b).indicator
    (fun h => f (frameEval h (extendFrame p.2.2 p.2.1))) (g * principalGLMap (𝓞 K) K (n+1) p.1)
  have hi : Function.Injective enc := by
    intro M N he
    have hh := congrArg (fun p : H => p.1.val * extendFrame p.2.2 p.2.1) he
    exact Subtype.ext ((hq M).symm.trans (hh.trans (hq N)))
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hi wt).trans_eq ?_)
  · apply ENNReal.tsum_le_tsum
    intro M
    simp only [wt,enc,Set.indicator_of_mem (hR M),frameEval_principal,hq,le_refl]
  · unfold wt H
    rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro B
    rw [ENNReal.tsum_prod']
    by_cases h : g * principalGLMap (𝓞 K) K (n+1) B ∈ frameRegion K b
    · simp [frameExtended,h]
    · simp [frameExtended,h]

end
end Matrices
