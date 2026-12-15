module

public import Matrices.CentralizerLocalHaar
public import Matrices.CentralizerSingle
public import Matrices.FiniteGLMassLower
public import Matrices.CentralizerEuler

@[expose] public section
namespace Matrices
open Matrix MeasureTheory Set Topology
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Subring F) (hO : ν (O : Set F) = 1)
    (ho : IsOpen (O : Set F)) (n : ℕ)

attribute [local instance] centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc
attribute [local instance] centralizer_gl_borel centralizer_gl_sc

local instance centralizer_matrix_add {R : Type*} [CommRing R] [MeasurableSpace R] [MeasurableAdd₂ R]
    (n : ℕ) : MeasurableAdd₂ (Matrix (Fin n) (Fin n) R) :=
  inferInstanceAs (MeasurableAdd₂ (Fin n → Fin n → R))

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F] [SecondCountableTopology F]
    [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] in
theorem centralizer_subring_range :
    range (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O → Matrix (Fin n) (Fin n) F) =
      centralizerCube O n := by
  ext A
  constructor
  · rintro ⟨B,rfl⟩ i j
    exact (B i j).property
  intro h
  exact ⟨Matrix.of fun i j => ⟨_,h i j⟩,rfl⟩

omit [T2Space F] in
include hO ho in
theorem centralizer_subring_grid :
    (centralizerGrid ν n).comap O.subtype.mapMatrix =
      residueMatrixMeasure (ν.comap (Subtype.val : O → F)) n := by
  let _ : MeasurableAdd₂ O := ⟨by
    exact (MeasurableEmbedding.subtype_coe ho.measurableSet).measurable_comp_iff.mp
      ((measurable_subtype_coe.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd))⟩
  let j : Matrix (Fin n) (Fin n) O →+ Matrix (Fin n) (Fin n) F := (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) F).toAddMonoidHom
  have hj : MeasurableEmbedding j := (ho.isOpenEmbedding_subtypeVal.matrix_map).measurableEmbedding
  have hμ : ((centralizerGrid ν n).comap j).IsAddLeftInvariant := embeddedAdditive_leftInvariant _ j hj
  have hp : IsProbabilityMeasure ((centralizerGrid ν n).comap j) := by
    refine embeddedAdditive_probability _ j hj ?_
    exact (congrArg (centralizerGrid ν n) (centralizer_subring_range O n)).trans
      (centralizerGrid_cube ν O hO n)
  let k := O.subtype.toAddMonoidHom
  have hk : MeasurableEmbedding k := MeasurableEmbedding.subtype_coe ho.measurableSet
  have hν : (ν.comap k).IsAddLeftInvariant := embeddedAdditive_leftInvariant _ k hk
  have hν' : IsProbabilityMeasure (ν.comap k) := embeddedAdditive_probability _ k hk
    (by change ν (range (Subtype.val : O → F)) = 1;rw [Subtype.range_val];exact hO)
  have he : (residueMatrixMeasure (ν.comap k) n).IsAddLeftInvariant :=
    inferInstanceAs ((Measure.pi (fun _ : Fin n =>
      Measure.pi (fun _ : Fin n => ν.comap k))).IsAddLeftInvariant)
  have he' : IsProbabilityMeasure (residueMatrixMeasure (ν.comap k) n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
      Measure.pi (fun _ : Fin n => ν.comap k))))
  exact centralizer_probability_eq ((centralizerGrid ν n).comap j)
    (residueMatrixMeasure (ν.comap k) n)

end
end Matrices
namespace Matrices
open Matrix MeasureTheory Set Topology
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Subring F) (hO : ν (O : Set F) = 1)
    (ho : IsOpen (O : Set F)) (n : ℕ)

attribute [local instance] centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc
attribute [local instance] centralizer_gl_borel centralizer_gl_sc

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F] [SecondCountableTopology F]
    [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] in
theorem centralizer_units_image :
    Units.val '' ((O.matrix (n:=Fin n)).toSubmonoid.units : Set (GL (Fin n) F)) =
      O.subtype.mapMatrix '' {M : Matrix (Fin n) (Fin n) O | IsUnit M} := by
  ext A
  constructor
  · rintro ⟨g,hg,rfl⟩
    let B : Matrix (Fin n) (Fin n) O := .of fun i j => ⟨_,hg.1 i j⟩
    let C : Matrix (Fin n) (Fin n) O := .of fun i j => ⟨_,hg.2 i j⟩
    have hi : Function.Injective (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) F) := by
      intro X Y h
      ext i j : 2
      exact congrArg (fun M => M i j) h
    have h₁ : B*C = 1 := hi (by rw [map_mul,map_one];exact g.val_inv)
    have h₂ : C*B = 1 := hi (by rw [map_mul,map_one];exact g.inv_val)
    exact ⟨B,⟨⟨B,C,h₁,h₂⟩,rfl⟩,rfl⟩
  rintro ⟨B,⟨g,rfl⟩,rfl⟩
  exact ⟨Units.map (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) F).toMonoidHom g,
    ⟨fun i j => (g.val i j).property,fun i j => (g.inv i j).property⟩,rfl⟩

include ho in
theorem centralizer_compact_mass :
    centralizerLocalWeighted ν O hO n ((O.matrix (n:=Fin n)).toSubmonoid.units : Set (GL (Fin n) F)) =
      residueMatrixMeasure (ν.comap (Subtype.val : O → F)) n {M | IsUnit M} := by
  let G := ((O.matrix (n:=Fin n)).toSubmonoid.units : Set (GL (Fin n) F))
  have ho' : IsOpen (O.matrix (n:=Fin n) : Set (Matrix (Fin n) (Fin n) F)) := by
    have he := (ho.isOpenEmbedding_subtypeVal.matrix_map (m:=Fin n) (n:=Fin n)).isOpen_range
    change IsOpen (centralizerCube (O : Set F) n)
    rw [←centralizer_subring_range]
    exact he
  have hm : MeasurableSet G := (Submonoid.isOpen_units ho').measurableSet
  have hw : ∀ g ∈ G, ENNReal.ofReal (centralizerWeight ν O hO g) = 1 := by
    intro g hg
    have hd : GeneralLinearGroup.det g ∈ O.toSubmonoid.units := by
      have hh (A : Matrix (Fin n) (Fin n) F) (hA : A ∈ centralizerCube O n) : A.det ∈ O := by
        rw [←centralizer_subring_range] at hA
        obtain ⟨M,rfl⟩ := hA
        rw [← O.subtype.map_det]
        exact M.det.property
      exact ⟨hh g.val hg.1,hh g.inv hg.2⟩
    rw [centralizerWeight,localScalarModule_integralUnit ν O hO _ hd,inv_one,one_pow,ENNReal.ofReal_one]
  rw [centralizerLocalWeighted,withDensity_apply _ hm,setLIntegral_congr_fun hm hw,lintegral_one,
      Measure.restrict_apply_univ,centralizerLocalAdditive,centralizer_val_open.measurableEmbedding.comap_apply,
      centralizer_units_image,← centralizer_subring_grid ν O hO ho n]
  exact ((ho.isOpenEmbedding_subtypeVal.matrix_map (m:=Fin n) (n:=Fin n)).measurableEmbedding.comap_apply
    _ _).symm

end
end Matrices
namespace Matrices
open Matrix MeasureTheory Set Topology
open scoped ENNReal Classical
noncomputable section

variable (E : Type*) [Field E] [Fintype E] (n : ℕ)

def centralizerGLCorrection : ℝ≥0∞ :=
  (Fintype.card (Matrix (Fin n) (Fin n) E) : ℝ≥0∞) * ((finiteGLSet E n).card : ℝ≥0∞)⁻¹

theorem centralizerCard_pos : 0 < (finiteGLSet E n).card :=
  Finset.card_pos.mpr ⟨1,by simp [finiteGLSet]⟩

theorem centralizerGLCorrection_pos : 0 < centralizerGLCorrection E n :=
  ENNReal.mul_pos (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.inv_ne_zero.mpr (by finiteness))

theorem centralizerGLCorrection_finite : centralizerGLCorrection E n ≠ ∞ :=
  ENNReal.mul_ne_top (by finiteness)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (centralizerCard_pos E n).ne'))

theorem centralizerGLCorrection_le :
    centralizerGLCorrection E n ≤ localResidueCorrection (Fintype.card E)^n := by
  let q := Fintype.card E
  let N := (finiteGLSet E n).card
  let M := Fintype.card (Matrix (Fin n) (Fin n) E)
  have hp : (1:ℝ) < q := by exact_mod_cast (show 1 < q from Fintype.one_lt_card)
  have hu : 0 < 1-(q:ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by linarith : 0 < (q:ℝ))).mpr hp)
  have hk : 0 < (N:ℝ) := by exact_mod_cast centralizerCard_pos E n
  have he : (M:ℝ) = ((q:ℝ)^n)^n := by
    change (Fintype.card (Matrix (Fin n) (Fin n) E):ℝ) = _
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card (Fin n → Fin n → E):ℝ) = _
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_pow]
  have hl : (M:ℝ) * (N:ℝ)⁻¹ ≤ ((1-(q:ℝ)⁻¹)⁻¹)^n := by
    rw [←div_eq_mul_inv,inv_pow,div_le_iff₀ hk,←div_eq_inv_mul,le_div_iff₀ (pow_pos hu n),he]
    exact finiteGLSet_card_lower E n
  have hc : centralizerGLCorrection E n = ENNReal.ofReal ((M:ℝ) * (N:ℝ)⁻¹) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hk,
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    rfl
  have hpos : 0 ≤ localGLFactor (Fintype.card E) 1 :=
    (inv_pos.mpr (localGLMass_pos Fintype.one_lt_card 1)).le
  rw [hc,centralizer_correction_eq _ Fintype.one_lt_card,← ENNReal.ofReal_pow hpos]
  apply ENNReal.ofReal_le_ofReal
  simpa [localGLFactor,localGLMass,q] using hl
end
end Matrices
namespace Matrices
open Matrix MeasureTheory Set Topology
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Subring F) [IsLocalRing O]
    [Fintype (IsLocalRing.ResidueField O)]
    (hO : ν (O : Set F) = 1) (ho : IsOpen (O : Set F)) (n : ℕ)

attribute [local instance] centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc
attribute [local instance] centralizer_gl_borel centralizer_gl_sc

def centralizerLocalHaar : Measure (GL (Fin n) F) :=
  centralizerGLCorrection (IsLocalRing.ResidueField O) n • centralizerLocalWeighted ν O hO n

include ho in
theorem centralizerLocalHaar_haar : (centralizerLocalHaar ν O hO n).IsHaarMeasure := by
  have hw := centralizerLocalWeighted_isHaar ν O hO ho n
  exact Measure.IsHaarMeasure.smul _ (centralizerGLCorrection_pos _ _).ne'
    (centralizerGLCorrection_finite _ _)

include ho in
theorem centralizerLocalHaar_integral_le (φ : Matrix (Fin n) (Fin n) F → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ g : GL (Fin n) F, ENNReal.ofReal (localScalarModule ν O hO (GeneralLinearGroup.det g))^n *
      φ g.val ∂centralizerLocalHaar ν O hO n ≤
      localResidueCorrection (Fintype.card (IsLocalRing.ResidueField O))^n *
      ∫⁻ x, φ x ∂centralizerGrid ν n := by
  rw [centralizerLocalHaar,lintegral_smul_measure]
  exact mul_le_mul' (centralizerGLCorrection_le _ _) (centralizerLocalWeighted_integral_le ν O hO ho φ hφ)

variable [MeasurableSpace (IsLocalRing.ResidueField O)]
    [MeasurableSingletonClass (IsLocalRing.ResidueField O)]
    [MeasurableAdd (IsLocalRing.ResidueField O)]

include ho in
theorem centralizerLocalHaar_compact (hm : Measurable (IsLocalRing.residue O)) :
    centralizerLocalHaar ν O hO n ((O.matrix (n:=Fin n)).toSubmonoid.units : Set (GL (Fin n) F)) = 1 := by
  have hj : MeasurableEmbedding (Subtype.val : O → F) := MeasurableEmbedding.subtype_coe ho.measurableSet
  let j : O →+ F := O.subtype.toAddMonoidHom
  have hμ : (ν.comap j).IsAddLeftInvariant := embeddedAdditive_leftInvariant ν j hj
  have hp : IsProbabilityMeasure (ν.comap j) := by
    apply embeddedAdditive_probability ν j hj
    change ν (range (Subtype.val : O → F)) = 1
    rw [Subtype.range_val]
    exact hO
  have he := residueMatrix_probability (ν.comap j) (IsLocalRing.residue O)
    (IsLocalRing.residue_surjective (R:=O)) hm n
  have hs : {M : Matrix (Fin n) (Fin n) O | ((IsLocalRing.residue O).mapMatrix M).det ≠ 0} =
      {M | IsUnit M} := by
    ext x
    rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,←RingHom.map_det,Matrix.isUnit_iff_isUnit_det]
    simp
  rw [hs] at he
  rw [centralizerLocalHaar,Measure.smul_apply,smul_eq_mul,centralizer_compact_mass ν O hO ho n]
  change centralizerGLCorrection _ n * residueMatrixMeasure (ν.comap j) n _ = 1
  rw [he,centralizerGLCorrection,mul_assoc,←mul_assoc _ ((finiteGLSet _ _).card:ℝ≥0∞),
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (centralizerCard_pos _ _).ne') (by finiteness),
    one_mul,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by finiteness)]

end
end Matrices
