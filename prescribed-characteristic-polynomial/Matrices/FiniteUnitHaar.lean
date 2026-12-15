module

public import Matrices.AdelicIntegralGL
public import Matrices.AdelicAdditiveCountable
public import Matrices.MatrixOneTopology
public import Matrices.OpenHaarNormalization

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Topology
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

abbrev FiniteIdeles := (FiniteAdeleRing (𝓞 K) K)ˣ

def integralIdeles : Subgroup (FiniteIdeles K) :=
  ((integralFiniteMap K).range.toSubmonoid).units

instance finiteIdeles_measurable : MeasurableSpace (FiniteIdeles K) := borel _
instance finiteIdeles_borel : BorelSpace (FiniteIdeles K) := ⟨rfl⟩

instance finiteIdeles_secondCountable : SecondCountableTopology (FiniteIdeles K) := by
  have ho : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

 theorem integralIdeles_compact_open :
    IsCompact (integralIdeles K : Set (FiniteIdeles K)) ∧ IsOpen (integralIdeles K : Set (FiniteIdeles K)) :=
  compact_open_units _ (integralFiniteMap_compact_range K) (integralFiniteMap_openEmbedding K).isOpen_range

def integralIdelesPositive : PositiveCompacts (FiniteIdeles K) where
  carrier := integralIdeles K
  isCompact' := (integralIdeles_compact_open K).1
  interior_nonempty' := by
    rw [(integralIdeles_compact_open K).2.interior_eq]
    exact ⟨1,(integralIdeles K).one_mem⟩

def finiteIdelesHaar : Measure (FiniteIdeles K) := Measure.haarMeasure (integralIdelesPositive K)

instance finiteIdelesHaar_haar : (finiteIdelesHaar K).IsHaarMeasure := by
  unfold finiteIdelesHaar
  infer_instance

 theorem finiteIdelesHaar_integral : finiteIdelesHaar K (integralIdeles K) = 1 :=
  Measure.haarMeasure_self

 theorem matrixOne_integral (g : FiniteAdelicGL K 1) :
    matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K) g ∈ integralIdeles K ↔ g ∈ IntegralFiniteGL K 1 := by
  change ((∃ a : IntegralAdeles K, integralFiniteMap K a = g.val 0 0) ∧
    (∃ b : IntegralAdeles K, integralFiniteMap K b = g.inv 0 0)) ↔
    ((∃ A : Matrix (Fin 1) (Fin 1) (IntegralAdeles K), integralMatrixMap K 1 A = g.val) ∧
    (∃ B : Matrix (Fin 1) (Fin 1) (IntegralAdeles K), integralMatrixMap K 1 B = g.inv))
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    constructor
    · refine ⟨fun _ _ => a,?_⟩
      apply Matrix.ext
      intro i j
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
      exact ha
    · refine ⟨fun _ _ => b,?_⟩
      apply Matrix.ext
      intro i j
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
      exact hb
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    exact ⟨⟨A 0 0,congrArg (fun M => M 0 0) hA⟩,⟨B 0 0,congrArg (fun M => M 0 0) hB⟩⟩

end
end Matrices
