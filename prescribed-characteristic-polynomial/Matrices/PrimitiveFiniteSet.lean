module

public import Matrices.IntegralVectorProbability
public import Matrices.LocalResidueCard

@[expose] public section

namespace Matrices
open Set MeasureTheory NumberField IsDedekindDomain Finset
open scoped Classical ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (a : ℕ)

abbrev ResidueAt (v : HeightOneSpectrum (𝓞 K)) :=
  IsLocalRing.ResidueField (v.adicCompletionIntegers K)

instance residueAt_finite (v : HeightOneSpectrum (𝓞 K)) : Finite (ResidueAt K v) :=
  completion_residue_finite (K:=K) v
instance residueAt_fintype (v : HeightOneSpectrum (𝓞 K)) : Fintype (ResidueAt K v) := Fintype.ofFinite _
instance residueAt_measurable (v : HeightOneSpectrum (𝓞 K)) : MeasurableSpace (ResidueAt K v) := ⊤
instance residueAt_discreteMeasurable (v : HeightOneSpectrum (𝓞 K)) :
    DiscreteMeasurableSpace (ResidueAt K v) := ⟨fun _ => trivial⟩

instance residueAt_discrete (v : HeightOneSpectrum (𝓞 K)) : DiscreteTopology (ResidueAt K v) :=
  completionResidue_discrete (K:=K) v
instance residueAt_borel (v : HeightOneSpectrum (𝓞 K)) : BorelSpace (ResidueAt K v) :=
  ⟨borel_eq_top_of_discrete.symm⟩

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

def integralResidueVector : (Fin a → IntegralAdeles K) →+ (∀ v : S, Fin a → ResidueAt K v.val) where
  toFun x v i := IsLocalRing.residue _ (x i v.val)
  map_zero' := by ext v i;exact map_zero _
  map_add' x y := by ext v i;exact map_add _ _ _

 theorem integralResidueVector_surjective : Function.Surjective (integralResidueVector K a S) := by
  intro z
  choose x hx using fun v : S => fun i : Fin a =>
    IsLocalRing.residue_surjective (R:=v.val.adicCompletionIntegers K) (z v i)
  let y (i : Fin a) (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletionIntegers K :=
    if hv : v ∈ S then x ⟨v,hv⟩ i else 0
  refine ⟨y,?_⟩
  ext v i
  change (IsLocalRing.residue _) (y i v.val) = z v i
  simp only [y,dite_eq_left v.property]
  exact hx v i


 theorem integralResidueVector_measurable : Measurable (integralResidueVector K a S) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro i
  have hc : Continuous (fun t : v.val.adicCompletionIntegers K =>
      (IsLocalRing.residue _ t : ResidueAt K v.val)) := continuous_quot_mk
  have hm : Measurable (fun t : v.val.adicCompletionIntegers K =>
      (IsLocalRing.residue _ t : ResidueAt K v.val)) := hc.measurable
  exact hm.comp ((measurable_pi_apply v.val).comp (measurable_pi_apply i))

 def finitePrimitiveResidues : Finset (∀ v : S, Fin a → ResidueAt K v.val) :=
  Fintype.piFinset (fun _ => Finset.univ.erase 0)

 theorem integralResidueVector_good (x : Fin a → IntegralAdeles K) :
    integralResidueVector K a S x ∈ finitePrimitiveResidues K a S ↔
      ∀ v ∈ S, ∃ i : Fin a, IsUnit (x i v) := by
  simp only [finitePrimitiveResidues,Fintype.mem_piFinset,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro h v hv
    have hh := h ⟨v,hv⟩
    change (fun i => IsLocalRing.residue _ (x i v)) ≠ 0 at hh
    have he : ∃ i, IsLocalRing.residue _ (x i v) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hh (funext hn)
    obtain ⟨i,hi⟩ := he
    exact ⟨i,IsLocalRing.residue_ne_zero_iff_isUnit _ |>.mp hi⟩
  · intro h v he
    obtain ⟨i,hi⟩ := h v.val v.property
    have hz := congrFun he i
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _ |>.mpr hi) hz

end
end Matrices
