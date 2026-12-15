module

public import Matrices.AdelicAdditiveVectorSplit
public import Matrices.AdelicAdditiveFiniteFibre

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveFiniteUnit (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Set (Fin n → FiniteAdeleRing (𝓞 K) K) := {v | ∀ i, v i ∈ (integralFiniteMap K).range}

theorem additiveFiniteUnit_measurable (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    MeasurableSet (additiveFiniteUnit K n) := by
  simp only [additiveFiniteUnit,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i)
    (integralFiniteMap_openEmbedding K).isOpen_range.measurableSet

theorem additiveFiniteUnit_mass (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    additiveFiniteVector K n (additiveFiniteUnit K n) = 1 := by
  have he : additiveFiniteUnit K n = Set.pi Set.univ (fun _ => Set.range (additiveIntegralMap (𝓞 K) K)) := by
    ext x; exact ⟨fun h i _ => h i,fun h i => h i (Set.mem_univ _)⟩
  rw [he,additiveFiniteVector,Measure.pi_pi]
  simp [additiveFiniteHaar_integral]

theorem additiveFiniteUnit_mem (g : AdelicGL K n)
    (hg : (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n) (x : AdelicVector K n)
    (hx : (fun i => (x i).2) ∈ additiveFiniteUnit K n) :
    (fun i => (adelicVectorAction g x i).2) ∈ additiveFiniteUnit K n := by
  intro i
  change (∑ j, g.val i j * x j).2 ∈ (integralFiniteMap K).range
  erw [Prod.snd_sum]
  exact Subring.sum_mem _ (fun j _ => Subring.mul_mem _
    ((finiteIntegral_entries _).mp hg.1 i j) (hx j))

theorem additiveArchAction (g : AdelicGL K n) (x : AdelicVector K n) :
    (fun i => (adelicVectorAction g x i).1) =
      (adelicGLProduct K n g).1.val *ᵥ (fun i => (x i).1) := by
  funext i
  change (∑ j, g.val i j * x j).1 = _
  erw [Prod.fst_sum]
  rfl

end
end Matrices
