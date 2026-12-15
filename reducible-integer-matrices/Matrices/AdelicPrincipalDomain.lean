module

public import Matrices.AdelicPrincipalGL
public import Matrices.AdelicAdditiveCountable
public import Matrices.DiscreteGroupDomain

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain MeasureTheory
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
    [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K]
    [Infinite R] [Ring.HasFiniteQuotients R] (n : ℕ)

instance generalAdelicGL_secondCountable : SecondCountableTopology (GeneralAdelicGL R K n) := by
  have hM : SecondCountableTopology (Matrix (Fin n) (Fin n) (AdeleRing R K)) := by
    change SecondCountableTopology (Fin n → Fin n → AdeleRing R K)
    infer_instance
  have hO : SecondCountableTopology (Matrix (Fin n) (Fin n) (AdeleRing R K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

instance generalAdelicGL_measurable : MeasurableSpace (GeneralAdelicGL R K n) := borel _
instance generalAdelicGL_borel : BorelSpace (GeneralAdelicGL R K n) := ⟨rfl⟩

 theorem principalGL_domain (μ : Measure (GeneralAdelicGL R K n)) :
    ∃ D : Set (GeneralAdelicGL R K n), MeasurableSet D ∧
      IsFundamentalDomain (principalGL R K n) D μ :=
  discrete_subgroup_domain (principalGL R K n) μ

end
end Matrices
