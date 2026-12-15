module

public import Matrices.CentralizerLocalJacobian

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Set F) (hO : ν O = 1) {n : ℕ}

attribute [local instance] centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc

def centralizerWeight (g : GL (Fin n) F) :=
  (localScalarModule ν O hO (GeneralLinearGroup.det g))⁻¹ ^ n

theorem centralizerWeight_pos (g : GL (Fin n) F) : 0 < centralizerWeight ν O hO g :=
  pow_pos (inv_pos.mpr (localScalarModule_pos ν O hO _)) _

theorem centralizerWeight_mul (g h : GL (Fin n) F) :
    centralizerWeight ν O hO (g*h) =
      centralizerWeight ν O hO g * centralizerWeight ν O hO h := by
  simp only [centralizerWeight,map_mul,mul_inv,mul_pow]

theorem centralizerGrid_map_left (g : GL (Fin n) F) :
    Measure.map (fun x => g.val*x) (centralizerGrid ν n) =
      ENNReal.ofReal (centralizerWeight ν O hO g) • centralizerGrid ν n := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (measurable_const_mul _) hS,Measure.smul_apply,smul_eq_mul]
  have he : (fun x => g.val*x) ⁻¹' S = centralizerLeft g⁻¹ '' S :=
    (centralizerLeft g).toEquiv.image_symm_eq_preimage S |>.symm
  rw [he,centralizerJac_scale ν O hO]
  have hh := centralizerJac_formula ν O hO g⁻¹
  rw [show GeneralLinearGroup.det g⁻¹ = (GeneralLinearGroup.det g)⁻¹ from map_inv _ _,localScalarModule_inv] at hh
  rw [← ENNReal.ofReal_toReal (centralizerJac_finite ν O hO g⁻¹)]
  exact congrArg (fun r => ENNReal.ofReal r * centralizerGrid ν n S) hh

theorem centralizerGrid_map_right (g : GL (Fin n) F) :
    Measure.map (fun x => x*g.val) (centralizerGrid ν n) =
      ENNReal.ofReal (centralizerWeight ν O hO g) • centralizerGrid ν n := by
  let t : GL (Fin n) F := ⟨g.valᵀ,g.invᵀ,
    by rw [← transpose_mul,g.inv_val,transpose_one],
    by rw [← transpose_mul,g.val_inv,transpose_one]⟩
  have he : (fun x => x*g.val) = transpose ∘ (fun x => t.val*x) ∘ transpose := by
    funext x;simp [t]
  have ht : MeasurePreserving transpose (centralizerGrid ν n) (centralizerGrid ν n) :=
    additive_transpose (Fin n) (Fin n) ν
  have hd : GeneralLinearGroup.det t = GeneralLinearGroup.det g := Units.ext (det_transpose _)
  rw [he,←Measure.map_map ht.measurable ((measurable_const_mul _).comp ht.measurable),
    ← Measure.map_map (measurable_const_mul _) ht.measurable,ht.map_eq,centralizerGrid_map_left ν O hO,
    Measure.map_smul,ht.map_eq]
  unfold centralizerWeight
  rw [hd]
  exact ht.measurable.aemeasurable

theorem centralizerGrid_map (g h : GL (Fin n) F) :
    Measure.map (fun x => g.val*x*h.val) (centralizerGrid ν n) =
      ENNReal.ofReal (centralizerWeight ν O hO (g*h)) • centralizerGrid ν n := by
  change Measure.map ((fun x => x*h.val) ∘ (fun x => g.val*x)) _ = _
  rw [←Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
    centralizerGrid_map_left ν O hO,Measure.map_smul,centralizerGrid_map_right ν O hO,
    smul_smul,centralizerWeight_mul, ENNReal.ofReal_mul (centralizerWeight_pos ν O hO g).le]
  exact (measurable_mul_const _).aemeasurable

end
end Matrices

namespace Matrices
open Matrix MeasureTheory Set Topology Filter
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] {n : ℕ}

theorem centralizer_val_open :
    IsOpenEmbedding (Units.val : GL (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap Units.continuous_val
    Units.val_injective ?_
  intro S hS
  obtain ⟨U,hU,rfl⟩ := Units.isEmbedding_embedProduct.isInducing.isOpen_iff.mp hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨g,hg,rfl⟩
  let M := Matrix (Fin n) (Fin n) F
  let e (x : M) := (x,MulOpposite.op x⁻¹)
  have hd : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  have he (u : GL (Fin n) F) : e u.val = Units.embedProduct M u := by
    change (u.val,MulOpposite.op u.val⁻¹) = (u.val,MulOpposite.op u.inv)
    rw [← Matrix.coe_units_inv]
    rfl
  have hec : ContinuousAt e g.val := by
    have hh : ContinuousAt Ring.inverse g.val.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd
    exact continuousAt_id.prodMk_nhds
      (MulOpposite.opHomeomorph.continuous.continuousAt.comp (continuousAt_matrix_inv g.val hh))
  have hu : e g.val ∈ U := by rw [he];exact hg
  have hdet : ∀ᶠ x in 𝓝 g.val, x.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.eventually_ne hd)
  filter_upwards [hec.preimage_mem_nhds (hU.mem_nhds hu),hdet] with x hx hx'
  let u := GeneralLinearGroup.mk'' x (isUnit_iff_ne_zero.mpr hx')
  refine ⟨u,?_,rfl⟩
  change Units.embedProduct M u ∈ U
  rw [← he]
  exact hx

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
    (ho : IsOpen (O : Set F)) {n : ℕ}

attribute [local instance] centralizer_matrix_borel centralizer_matrix_lc centralizer_matrix_sc

local instance centralizer_gl_borel : BorelSpace (GL (Fin n) F) :=
  units_borel_of_inducing _ centralizer_val_open.isEmbedding.isInducing

local instance centralizer_gl_sc : SecondCountableTopology (GL (Fin n) F) :=
  centralizer_val_open.isEmbedding.secondCountableTopology

def centralizerLocalAdditive (n : ℕ) : Measure (GL (Fin n) F) :=
  (centralizerGrid ν n).comap Units.val

def centralizerLocalWeighted (n : ℕ) : Measure (GL (Fin n) F) :=
  (centralizerLocalAdditive ν n).withDensity (fun g => ENNReal.ofReal (centralizerWeight ν O hO g))

theorem centralizerLocalAdditive_map (g h : GL (Fin n) F) :
    Measure.map (fun x => g*x*h) (centralizerLocalAdditive ν n) =
      ENNReal.ofReal (centralizerWeight ν O hO (g*h)) • centralizerLocalAdditive ν n := by
  apply scaled_comap centralizer_val_open.measurableEmbedding
    ((measurable_const_mul g.val).mul_const h.val) _ _ (fun _ => rfl)
  · exact centralizerGrid_map ν O hO g h
  · intro x y he
    have hh := congrArg (fun M => g.inv*M*h.inv) he
    simpa [mul_assoc,←mul_assoc g.inv] using hh
  · exact (mul_right_surjective h).comp (mul_left_surjective g)

include ho in
omit [T2Space F] in
theorem centralizerWeight_continuous : Continuous (centralizerWeight ν O hO (n:=n)) := by
  have hd : Continuous (GeneralLinearGroup.det (n:=Fin n) (R:=F)) := by
    exact Units.isEmbedding_val₀.continuous_iff.mpr Units.continuous_val.matrix_det
  exact (((localScalarModule_continuous ν O hO ho).comp hd).inv₀
    (fun g => (localScalarModule_pos ν O hO _).ne')).pow _

include ho in
theorem centralizerLocalWeighted_preserving (g h : GL (Fin n) F) :
    MeasurePreserving (fun x => g*x*h) (centralizerLocalWeighted ν O hO n)
      (centralizerLocalWeighted ν O hO n) := by
  apply Prescribed.weighted_preserving (μ:=centralizerLocalAdditive ν n)
    (continuous_const.mul continuous_id |>.mul continuous_const).measurable
    (centralizerWeight_continuous ν O hO ho).measurable.ennreal_ofReal
    (c:=ENNReal.ofReal (centralizerWeight ν O hO (g*h)))
    (ENNReal.ofReal_pos.mpr (centralizerWeight_pos ν O hO _)).ne'
    ENNReal.ofReal_ne_top (centralizerLocalAdditive_map ν O hO g h)
  intro x
  rw [← ENNReal.ofReal_mul (centralizerWeight_pos ν O hO (g*h)).le]
  simp only [Pi.mul_apply,id_eq,centralizerWeight_mul]; ring_nf

include ho in
theorem centralizerLocalWeighted_isHaar (n : ℕ) :
    (centralizerLocalWeighted ν O hO n).IsHaarMeasure := by
  have hj : MeasurableEmbedding (Units.val : GL (Fin n) F → Matrix (Fin n) (Fin n) F) :=
    centralizer_val_open.measurableEmbedding
  have hfin : IsFiniteMeasureOnCompacts (centralizerLocalAdditive ν n) := by
    constructor
    intro S hS
    rw [centralizerLocalAdditive,hj.comap_apply]
    exact (hS.image Units.continuous_val).measure_lt_top
  have hpos : Measure.IsOpenPosMeasure (centralizerLocalAdditive ν n) := by
    constructor
    intro S hS hn
    rw [centralizerLocalAdditive,hj.comap_apply]
    exact (centralizer_val_open.isOpenMap S hS).measure_ne_zero _ (hn.image _)
  apply Prescribed.gl_haar_of_weight (j:=id) MeasurableEmbedding.id
    (Homeomorph.refl _).isOpenMap continuous_id (centralizerLocalAdditive ν n)
    (centralizerWeight ν O hO) (centralizerWeight_continuous ν O hO ho).measurable
    (centralizerWeight_continuous ν O hO ho) (centralizerWeight_pos ν O hO)
    1 one_ne_zero ENNReal.one_ne_top (centralizerLocalWeighted ν O hO n) ?_
    (centralizerLocalWeighted_preserving ν O hO ho)
  rw [one_smul]
  exact (Measure.comap_id _).symm

include ho in
theorem centralizerLocalWeighted_integral_le (φ : Matrix (Fin n) (Fin n) F → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ g : GL (Fin n) F, ENNReal.ofReal (localScalarModule ν O hO (GeneralLinearGroup.det g))^n *
      φ g.val ∂centralizerLocalWeighted ν O hO n ≤ ∫⁻ x, φ x ∂centralizerGrid ν n := by
  have hd : Continuous (GeneralLinearGroup.det (n:=Fin n) (R:=F)) := by
    exact Units.isEmbedding_val₀.continuous_iff.mpr Units.continuous_val.matrix_det
  have hm := (localScalarModule_continuous ν O hO ho).comp hd
  have hj : MeasurableEmbedding (Units.val : GL (Fin n) F → Matrix (Fin n) (Fin n) F) :=
    centralizer_val_open.measurableEmbedding
  have hfun : Measurable (fun g : GL (Fin n) F => ENNReal.ofReal (localScalarModule ν O hO (GeneralLinearGroup.det g))^n * φ g.val) :=
    (hm.measurable.ennreal_ofReal.pow_const n).mul (hφ.comp hj.measurable)
  rw [centralizerLocalWeighted,lintegral_withDensity_eq_lintegral_mul _
    (centralizerWeight_continuous ν O hO ho).measurable.ennreal_ofReal
    hfun]
  refine le_trans (b := ∫⁻ g : GL (Fin n) F, φ g.val ∂centralizerLocalAdditive ν n) ?_ ?_
  · apply le_of_eq
    apply lintegral_congr
    intro g
    have hu := localScalarModule_pos ν O hO (GeneralLinearGroup.det g)
    unfold centralizerWeight
    dsimp only [Pi.mul_apply]
    rw [←mul_assoc,ENNReal.ofReal_pow (inv_pos.mpr hu).le,←mul_pow,
      ←ENNReal.ofReal_mul (inv_pos.mpr hu).le,inv_mul_cancel₀ hu.ne',ENNReal.ofReal_one,one_pow,one_mul]
  rw [← hj.lintegral_map,centralizerLocalAdditive,hj.map_comap]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end
end Matrices
