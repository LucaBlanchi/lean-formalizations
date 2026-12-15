module

public import Matrices.CentralizerProduct
public import Matrices.CentralizerEuler

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def centralizerFiniteCoord (g : FiniteAdelicGL K 1) (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ where
  val := g.val 0 0 v
  inv := g.inv 0 0 v
  val_inv := by
    have h : g.val 0 0 * g.inv 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun A => A 0 0) g.val_inv
    exact congrArg (fun x : FiniteAdeleRing (𝓞 K) K => x v) h
  inv_val := by
    have h : g.inv 0 0 * g.val 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun A => A 0 0) g.inv_val
    exact congrArg (fun x : FiniteAdeleRing (𝓞 K) K => x v) h

def centralizerFiniteSupport (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Set (FiniteAdelicGL K 1) :=
  {g | (∀ v, g.val 0 0 v ∈ v.adicCompletionIntegers K) ∧
       (∀ v ∉ S, g.inv 0 0 v ∈ v.adicCompletionIntegers K)}

def centralizerFiniteWeight (S : Finset (HeightOneSpectrum (𝓞 K))) (g : FiniteAdelicGL K 1) : ℝ≥0∞ :=
  (centralizerFiniteSupport S).indicator
    (fun h => ∏ v ∈ S, ENNReal.ofReal (localAdicModule K v (centralizerFiniteCoord h v))) g

def CentralizerFiniteBound (S : Finset (HeightOneSpectrum (𝓞 K))) : Prop :=
  (∫⁻ g, centralizerFiniteWeight S g ∂finiteAdelicHaar K 1) ≤
    ∏ v ∈ S, localResidueCorrection v.asIdeal.absNorm

end
end Matrices
