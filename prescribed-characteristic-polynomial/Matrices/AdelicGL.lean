module

public import Matrices.AdelicLocalCompact
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

namespace Matrices
open NumberField
noncomputable section

abbrev MatrixAdeles (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)

abbrev AdelicGL (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  (MatrixAdeles K n)ˣ

instance adeleRing_t2 (K : Type*) [Field K] [NumberField K] :
    T2Space (AdeleRing (𝓞 K) K) := number_field_adele_t2 K

instance adeleRing_locallyCompact (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (AdeleRing (𝓞 K) K) := number_field_adeles_locallyCompact K

theorem adelicGL_locallyCompact (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    LocallyCompactSpace (AdelicGL K n) := by
  have hM : LocallyCompactSpace (MatrixAdeles K n) := by
    change LocallyCompactSpace (Fin n → Fin n → AdeleRing (𝓞 K) K)
    infer_instance
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

end
end Matrices
