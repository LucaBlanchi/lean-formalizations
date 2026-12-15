module

public import Matrices.CentralizerLocalNormalization
public import Matrices.AdicMultiplicativeHaar
public import Matrices.PrimitiveFiniteProbability
public import Matrices.AdelicGLTopology
public import Matrices.AdelicAdditiveFiniteStab
public import Matrices.RestrictedHaarCylinder

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology MeasureTheory Matrix
open scoped ENNReal Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ) (v : HeightOneSpectrum (𝓞 K))

attribute [local instance] centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc
attribute [local instance] adicIntegerResidue_fintype adicIntegerResidue_measurable
  adicIntegerResidue_singleton adicIntegerResidue_add

abbrev CentralizerGL := GL (Fin n) (v.adicCompletion K)

def centralizerAdicCompact : Subgroup (CentralizerGL K n v) :=
  ((Valued.v.integer : Subring (v.adicCompletion K)).matrix (n:=Fin n)).toSubmonoid.units

instance centralizerAdic_borel : BorelSpace (CentralizerGL K n v) :=
  centralizer_gl_borel

instance centralizerAdic_sc : SecondCountableTopology (CentralizerGL K n v) :=
  centralizer_gl_sc

instance centralizerAdic_lc : LocallyCompactSpace (CentralizerGL K n v) :=
  centralizer_val_open.locallyCompactSpace

theorem centralizerAdic_compact_open :
    IsCompact (centralizerAdicCompact K n v : Set (CentralizerGL K n v)) ∧
      IsOpen (centralizerAdicCompact K n v : Set (CentralizerGL K n v)) := by
  let O : Subring (v.adicCompletion K) := Valued.v.integer
  have hc : IsCompact (O : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr (adic_integer_compact (K:=K) v)
  have ho : IsOpen (O : Set (v.adicCompletion K)) := Valued.isOpen_valuationSubring _
  have he : (O.matrix (n:=Fin n) : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K))) =
      (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => (O : Set (v.adicCompletion K))))) := by
    ext x; exact ⟨fun h i _ j _ => h i j,fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  apply compact_open_units (O.matrix (n:=Fin n)).toSubmonoid
  · change IsCompact (O.matrix (n:=Fin n) : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hc
  · change IsOpen (O.matrix (n:=Fin n) : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    rw [he]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => ho

instance centralizerAdicCompact_compact : CompactSpace (centralizerAdicCompact K n v) :=
  isCompact_iff_compactSpace.mp (centralizerAdic_compact_open K n v).1

def centralizerAdicHaar : Measure (CentralizerGL K n v) :=
  centralizerLocalHaar (localAdditiveHaar K v) Valued.v.integer (localAdditiveHaar_integer K v) n

instance centralizerAdicHaar_haar : (centralizerAdicHaar K n v).IsHaarMeasure :=
  centralizerLocalHaar_haar (localAdditiveHaar K v) Valued.v.integer
    (localAdditiveHaar_integer K v) (Valued.isOpen_valuationSubring _) n

theorem centralizerAdicHaar_compact : centralizerAdicHaar K n v (centralizerAdicCompact K n v) = 1 := by
  apply centralizerLocalHaar_compact (localAdditiveHaar K v) Valued.v.integer
    (localAdditiveHaar_integer K v) (Valued.isOpen_valuationSubring _) n
  have hc : Continuous (fun x : v.adicCompletionIntegers K =>
      (IsLocalRing.residue _ x : ResidueAt K v)) := continuous_quot_mk
  exact hc.measurable

theorem centralizerAdicHaar_integral_le
    (φ : Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ g, ENNReal.ofReal (localAdicModule K v (GeneralLinearGroup.det g))^n *
      φ g.val ∂centralizerAdicHaar K n v ≤
      localResidueCorrection v.asIdeal.absNorm ^ n *
      ∫⁻ x, φ x ∂centralizerGrid (localAdditiveHaar K v) n := by
  rw [← residueAt_card K v]
  exact centralizerLocalHaar_integral_le (localAdditiveHaar K v) Valued.v.integer
    (localAdditiveHaar_integer K v) (Valued.isOpen_valuationSubring _) n φ hφ

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
local instance centralizerPlaces_countable : Countable (HeightOneSpectrum (𝓞 K)) :=
  finite_places_countable (𝓞 K) K

def centralizerRestricted : FiniteAdelicGL K n ≃ₜ*
    RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => CentralizerGL K n v)
      (fun v => (centralizerAdicCompact K n v : Set (CentralizerGL K n v))) cofinite :=
  glRestrictedContinuousEquiv (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (Valued.v.integer : Subring (v.adicCompletion K))) n
    (fun _ => Valued.isOpen_valuationSubring _)

theorem centralizerRestricted_integral (g : FiniteAdelicGL K n) :
    g ∈ IntegralFiniteGL K n ↔ ∀ v, centralizerRestricted K n g v ∈ centralizerAdicCompact K n v := by
  change (g.val ∈ (integralMatrixMap K n).range ∧ g.inv ∈ (integralMatrixMap K n).range) ↔ _
  rw [finiteIntegral_entries,finiteIntegral_entries]
  constructor
  · intro h v
    exact ⟨fun i j => additive_finite_membership.mp (h.1 i j) v,
           fun i j => additive_finite_membership.mp (h.2 i j) v⟩
  intro h
  exact ⟨fun i j => additive_finite_membership.mpr fun v => (h v).1 i j,
         fun i j => additive_finite_membership.mpr fun v => (h v).2 i j⟩

abbrev RestrictedCentralizer := RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => CentralizerGL K n v)
  (fun v => (centralizerAdicCompact K n v : Set (CentralizerGL K n v))) cofinite

instance centralizerRP_open : Fact (∀ v : HeightOneSpectrum (𝓞 K),
    IsOpen (centralizerAdicCompact K n v : Set (CentralizerGL K n v))) := ⟨fun v => (centralizerAdic_compact_open K n v).2⟩

instance centralizerRP_measurable : MeasurableSpace (RestrictedCentralizer K n) := borel _
instance centralizerRP_borel : BorelSpace (RestrictedCentralizer K n) := ⟨rfl⟩
instance centralizerRP_secondCountable : SecondCountableTopology (RestrictedCentralizer K n) :=
  (centralizerRestricted K n).symm.isEmbedding.secondCountableTopology

def centralizerRPHaar : Measure (RestrictedCentralizer K n) :=
  Measure.map (centralizerRestricted K n) (finiteAdelicHaar K n)

instance centralizerRPHaar_haar : (centralizerRPHaar K n).IsHaarMeasure :=
  (centralizerRestricted K n).isHaarMeasure_map _

 theorem centralizerRPHaar_standard :
    centralizerRPHaar K n {g : RestrictedCentralizer K n | ∀ v, g v ∈ centralizerAdicCompact K n v} = 1 := by
  have hs : MeasurableSet {g : RestrictedCentralizer K n | ∀ v, g v ∈ centralizerAdicCompact K n v} :=
    (RestrictedProduct.isOpen_forall_mem (fun v => (centralizerAdic_compact_open K n v).2)).measurableSet
  have hm : Measurable (fun x : FiniteAdelicGL K n => centralizerRestricted K n x) :=
    (centralizerRestricted K n).continuous_toFun.measurable
  rw [centralizerRPHaar,Measure.map_apply hm hs]
  have he : (centralizerRestricted K n) ⁻¹' {g : RestrictedCentralizer K n | ∀ v, g v ∈ centralizerAdicCompact K n v} =
      (IntegralFiniteGL K n : Set (FiniteAdelicGL K n)) := by
    ext x
    exact (centralizerRestricted_integral K n x).symm
  rw [he,finiteAdelicHaar_integral]

local instance centralizersCylinderSubgroup_borel (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (centralizerAdicCompact K n v) :=
  inferInstanceAs (BorelSpace {x : CentralizerGL K n v // x ∈ centralizerAdicCompact K n v})
local instance centralizersCylinderSubgroup_secondCountable (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (centralizerAdicCompact K n v) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance centralizersCylinderTail_borel (S : Finset (HeightOneSpectrum (𝓞 K))) :
    BorelSpace (RestrictedTail (fun v => CentralizerGL K n v) (centralizerAdicCompact K n) S) := by
  change BorelSpace (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, centralizerAdicCompact K n v.val)
  infer_instance

 theorem centralizerRP_cylinder (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (centralizerRPHaar K n).comap (restrictedProductChart (fun v => CentralizerGL K n v) (centralizerAdicCompact K n) S) =
      (Measure.pi (fun v : S => centralizerAdicHaar K n v.val)).prod
        (compactGroupHaar (RestrictedTail (fun v => CentralizerGL K n v) (centralizerAdicCompact K n) S)) := by
  exact restricted_haar_cylinder (fun v => CentralizerGL K n v) (centralizerAdicCompact K n)
    (fun v => (centralizerAdic_compact_open K n v).2) S (centralizerRPHaar K n)
    (centralizerAdicHaar K n) (centralizerAdicHaar_compact K n) (centralizerRPHaar_standard K n)

end
end Matrices
