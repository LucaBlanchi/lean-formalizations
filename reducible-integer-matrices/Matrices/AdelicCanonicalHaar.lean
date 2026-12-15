module

public import Matrices.AdelicArchSplit
public import Matrices.UnitsBorel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Matrix
open scoped Matrix.Norms.Operator
noncomputable section

instance realGL_secondCountable (n : ℕ) : SecondCountableTopology (GL (Fin n) ℝ) := by
  have hm : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

instance complexGL_secondCountable (n : ℕ) : SecondCountableTopology (GL (Fin n) ℂ) := by
  have hm : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

instance realGL_locallyCompact (n : ℕ) : LocallyCompactSpace (GL (Fin n) ℝ) := by
  have hm : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  exact Units.isOpenEmbedding_val.locallyCompactSpace

instance complexGL_locallyCompact (n : ℕ) : LocallyCompactSpace (GL (Fin n) ℂ) := by
  have hm : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  exact Units.isOpenEmbedding_val.locallyCompactSpace

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

instance realPlaces_fintype : Fintype (RealPlaces K) := Fintype.ofFinite _
instance complexPlaces_fintype : Fintype (ComplexPlaces K) := Fintype.ofFinite _

def archPlacesHaar : Measure (ArchPlacesGL K n) :=
  (Measure.pi (fun _ : RealPlaces K => Prescribed.realGLHaar (Fin n))).prod
    (Measure.pi (fun _ : ComplexPlaces K => Prescribed.complexGLHaar n))

instance archPlacesHaar_haar : (archPlacesHaar K n).IsHaarMeasure := by
  have hr : (Measure.pi (fun _ : RealPlaces K => Prescribed.realGLHaar (Fin n))).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  have hc : (Measure.pi (fun _ : ComplexPlaces K => Prescribed.complexGLHaar n)).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  unfold archPlacesHaar
  exact Measure.prod.instIsHaarMeasure _ _

instance archPlacesHaar_sigmaFinite : SigmaFinite (archPlacesHaar K n) := by
  unfold archPlacesHaar
  infer_instance

def archAdelicHaar : Measure (ArchAdelicGL K n) :=
  Measure.map (archGLSplit K n).symm (archPlacesHaar K n)

instance archAdelicHaar_haar : (archAdelicHaar K n).IsHaarMeasure := by
  unfold archAdelicHaar
  exact (archGLSplit K n).symm.isHaarMeasure_map _

instance archAdelicHaar_sigmaFinite : SigmaFinite (archAdelicHaar K n) := by
  unfold archAdelicHaar
  exact (archGLSplit K n).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map

def canonicalAdelicHaar : Measure (AdelicGL K n) :=
  productAdelicHaar K n (archAdelicHaar K n)

instance canonicalAdelicHaar_haar : (canonicalAdelicHaar K n).IsHaarMeasure := by
  unfold canonicalAdelicHaar
  infer_instance

end
end Matrices
