module

public import Matrices.LocalScalarCompact
public import Matrices.AdelicAdditiveCountable
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

instance localAdic_measurable : MeasurableSpace (v.adicCompletion K) := borel _
instance localAdic_borel : BorelSpace (v.adicCompletion K) := ⟨rfl⟩
instance localAdic_secondCountable : SecondCountableTopology (v.adicCompletion K) :=
  finite_adic_secondCountable (𝓞 K) K v
instance localAdic_locallyCompact : LocallyCompactSpace (v.adicCompletion K) :=
  adic_completion_locallyCompact (K:=K) v

def localIntegerPositive : PositiveCompacts (v.adicCompletion K) where
  carrier := v.adicCompletionIntegers K
  isCompact' := isCompact_iff_compactSpace.mpr (adic_integer_compact (K:=K) v)
  interior_nonempty' := by
    have ho : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      Valued.isOpen_valuationSubring (v.adicCompletion K)
    rw [ho.interior_eq]
    exact ⟨0,zero_mem _⟩

def localAdditiveHaar : Measure (v.adicCompletion K) :=
  Measure.addHaarMeasure (localIntegerPositive K v)

instance localAdditiveHaar_haar : (localAdditiveHaar K v).IsAddHaarMeasure := by
  unfold localAdditiveHaar
  infer_instance

 theorem localAdditiveHaar_integer :
    localAdditiveHaar K v (v.adicCompletionIntegers K) = 1 :=
  Measure.addHaarMeasure_self

def localAdicModule : (v.adicCompletion K)ˣ →* ℝ :=
  localScalarModule (localAdditiveHaar K v) (v.adicCompletionIntegers K)
    (localAdditiveHaar_integer K v)

 theorem localAdicModule_continuous : Continuous (localAdicModule K v) :=
  localScalarModule_continuous (localAdditiveHaar K v) (Valued.v.integer)
    (localAdditiveHaar_integer K v) (Valued.isOpen_valuationSubring (v.adicCompletion K))

 theorem localAdicModule_pos (c : (v.adicCompletion K)ˣ) : 0 < localAdicModule K v c :=
  localScalarModule_pos _ _ (localAdditiveHaar_integer K v) c

end
end Matrices
