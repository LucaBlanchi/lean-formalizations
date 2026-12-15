module

public import Matrices.CentralizerSquareBound
public import Matrices.CentralizerBlockDensity

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Filter Set Topology
open scoped ENNReal Classical
noncomputable section

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableAdd E] [TopologicalSpace F] [IsTopologicalAddGroup F] [BorelSpace F]
    [LocallyCompactSpace F] [SecondCountableTopology F]

/-- Every measurable homomorphism mapping a subgroup onto the target
transports Haar from the subgroup once the mass of one neighbourhood is fixed. -/
theorem centralizer_additive_push (μ : Measure E) [μ.IsAddLeftInvariant]
    (ν : Measure F) [ν.IsAddHaarMeasure] (r : E →+ F) (hr : Measurable r)
    (H : AddSubgroup E) (hs : ∀ y, ∃ x ∈ H, r x = y)
    (U : Set F) (hU : IsOpen U) (hz : 0 ∈ U) (hu : ν U = 1)
    (hm : μ (r ⁻¹' U ∩ (H : Set E)) = 1) :
    MeasurePreserving r (μ.restrict H) ν := by
  let ρ := (μ.restrict H).map r
  have hp (s : Set F) (h : MeasurableSet s) :
      ρ s = μ (r ⁻¹' s ∩ (H : Set E)) := by
    unfold ρ
    rw [Measure.map_apply hr h,Measure.restrict_apply (hr h)]
  have he : ρ.IsAddLeftInvariant := by
    constructor
    intro y
    obtain ⟨x,hx,rfl⟩ := hs y
    ext s h
    rw [Measure.map_apply (measurable_const_add (r x)) h,
      hp _ ((measurable_const_add (r x)) h),hp _ h]
    conv_rhs => rw [←measure_preimage_add μ x]
    congr 1
    ext z
    simp only [mem_inter_iff,mem_preimage,map_add,SetLike.mem_coe]
    exact and_congr_right (fun _ => (H.add_mem_cancel_left hx).symm)
  have heU : ρ U = 1 := (hp U hU.measurableSet).trans hm
  have hlf : IsLocallyFiniteMeasure ρ := by
    constructor
    intro y
    refine ⟨(fun z => -y + z) ⁻¹' U,?_,?_⟩
    · exact (hU.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hz)
    rw [measure_preimage_add,heU]
    exact ENNReal.one_lt_top
  let c := Measure.addHaarScalarFactor ρ ν
  have hρ : ρ = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have hc : (c : ℝ≥0∞) = 1 := by
    rw [hρ,Measure.smul_apply,hu] at heU
    simpa using heU
  have h1 : c = 1 := ENNReal.coe_injective (by simpa using hc)
  rw [h1,one_smul] at hρ
  exact ⟨hr,hρ⟩

end
end Matrices
namespace Matrices
open NumberField MeasureTheory Filter Set Topology IsDedekindDomain Prescribed
open scoped ENNReal Classical
noncomputable section

variable (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
set_option maxHeartbeats 1000000
attribute [local instance] centralizerPlaces_countable centralizer_matrix_borel
  centralizer_matrix_lc centralizer_matrix_sc

def centralizerAdditiveTail : AddSubgroup (Rect n n (FinRing K)) where
  carrier := {x | ∀ i j v, v ∉ S → x i j v ∈ v.adicCompletionIntegers K}
  zero_mem' _ _ _ _ := zero_mem _
  add_mem' hx hy i j v hv := add_mem (hx i j v hv) (hy i j v hv)
  neg_mem' hx i j v hv := neg_mem (hx i j v hv)

def centralizerFiniteProject : Rect n n (FinRing K) →+ CentralizerPlacesMatrix K n S where
  toFun x v := Matrix.of fun i j => x i j v.val
  map_zero' := rfl
  map_add' _ _ := rfl

def centralizerInsert (y : CentralizerPlacesMatrix K n S) : Rect n n (FinRing K) :=
  fun i j => ⟨fun v => if h : v ∈ S then y ⟨v,h⟩ i j else (0 : v.adicCompletion K),by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    rw [dite_eq_right (show v ∉ S from hv)]
    exact zero_mem _⟩

theorem centralizerInsert_mem (y : CentralizerPlacesMatrix K n S) :
    centralizerInsert K n S y ∈ centralizerAdditiveTail K n S := by
  intro i j v hv
  have h : centralizerInsert K n S y i j v = 0 :=
    (show (if h : v ∈ S then y ⟨v,h⟩ i j else (0 : v.adicCompletion K)) = 0 by rw [dite_eq_right hv])
  rw [h]
  exact zero_mem _

theorem centralizerFiniteProject_insert (y : CentralizerPlacesMatrix K n S) :
    centralizerFiniteProject K n S (centralizerInsert K n S y) = y := by
  funext v
  apply Matrix.ext
  intro i j
  exact dite_eq_left v.property

theorem centralizerFiniteProject_preserving :
    MeasurePreserving (centralizerFiniteProject K n S)
      ((additiveGrid (Fin n) (Fin n) (additiveFiniteHaar (𝓞 K) K)).restrict
        (centralizerAdditiveTail K n S)) (centralizerPlacesGrid K n S) := by
  let U := Set.pi univ (fun v : S =>
    centralizerCube (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)) n)
  have hν : (centralizerPlacesGrid K n S).IsAddHaarMeasure := by
    unfold centralizerPlacesGrid
    exact Measure.pi.isAddHaarMeasure _
  have hμ : (additiveGrid (Fin n) (Fin n) (additiveFiniteHaar (𝓞 K) K)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  refine centralizer_additive_push _ _ _ ?_ _ (fun y =>
    ⟨_,centralizerInsert_mem K n S y,centralizerFiniteProject_insert K n S y⟩) U ?_ ?_ ?_ ?_
  · apply Measurable.of_eval
    intro v
    have hc : Continuous (fun x : Rect n n (FinRing K) => centralizerFiniteProject K n S x v) :=
      continuous_pi fun i => continuous_pi fun j => (RestrictedProduct.continuous_eval v.val).comp
        ((continuous_apply j).comp (continuous_apply i))
    exact hc.measurable
  · apply isOpen_set_pi Set.finite_univ
    intro v _
    rw [show centralizerCube (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)) n =
      ⋂ i, ⋂ j, {X : Matrix (Fin n) (Fin n) (v.val.adicCompletion K) | X i j ∈ v.val.adicCompletionIntegers K} by
      ext X; simp only [centralizerCube,mem_ofPred_eq,mem_iInter]; rfl]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (Valued.isOpen_valuationSubring _).preimage ((continuous_apply j).comp (continuous_apply i))
  · exact fun _ _ _ _ => zero_mem _
  · unfold centralizerPlacesGrid U
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one (fun v _ => centralizerGrid_cube _ _ (localAdditiveHaar_integer K v.val) n)
  · let O := (additiveIntegralMap (𝓞 K) K).range
    have he : (centralizerFiniteProject K n S) ⁻¹' U ∩ (centralizerAdditiveTail K n S : Set _) =
        centralizerCube (O : Set (FinRing K)) n := by
      ext x
      constructor
      · intro h i j
        apply additive_finite_membership.mpr
        intro v
        by_cases hv : v ∈ S
        · exact h.1 ⟨v,hv⟩ (mem_univ _) i j
        exact h.2 i j v hv
      intro h
      exact ⟨fun v _ i j => additive_finite_membership.mp (h i j) v.val,
        fun i j v _ => additive_finite_membership.mp (h i j) v⟩
    rw [he]
    have hh : centralizerCube (O : Set (FinRing K)) n =
        (Set.pi univ (fun _ : Fin n => Set.pi univ (fun _ : Fin n => (O : Set (FinRing K)))) :
          Set (Rect n n (FinRing K))) := by
      ext x
      exact ⟨fun h i _ j _ => h i j,fun h i j => h i (mem_univ _) j (mem_univ _)⟩
    change additiveGrid (Fin n) (Fin n) (additiveFiniteHaar (𝓞 K) K) (centralizerCube (O : Set (FinRing K)) n) = 1
    erw [hh,Measure.pi_pi]
    have hO : additiveFiniteHaar (𝓞 K) K O = 1 := additiveFiniteHaar_integral (𝓞 K) K
    simp [Measure.pi_pi,hO]

end
end Matrices

namespace Matrices
open NumberField MeasureTheory Filter Set Topology IsDedekindDomain Prescribed
open scoped ENNReal Classical
noncomputable section

variable (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
attribute [local instance] centralizerPlaces_countable centralizer_matrix_borel
  centralizer_matrix_lc centralizer_matrix_sc

theorem centralizerInsert_continuous : Continuous (centralizerInsert K n S) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let f : CentralizerPlacesMatrix K n S →
      RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
        (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (𝓟 ((S : Set _)ᶜ)) :=
    fun y => ⟨(centralizerInsert K n S y i j).val, centralizerInsert_mem K n S y i j⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro v
    change Continuous (fun y : CentralizerPlacesMatrix K n S =>
      if h : v ∈ S then y ⟨v,h⟩ i j else (0 : v.adicCompletion K))
    by_cases h : v ∈ S
    · simp only [dite_eq_left h]
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_apply (⟨v,h⟩ : S)))
    simp only [dite_eq_right h]
    exact continuous_const
  exact (RestrictedProduct.continuous_inclusion (finitePiece_le S)).comp hf

def centralizerExpand (x : CentralizerFullGrid K n S) : Rect n n (AdeleRing (𝓞 K) K) :=
  fun i j => (x.1 i j,centralizerInsert K n S x.2 i j)

theorem centralizerExpand_continuous : Continuous (centralizerExpand K n S) :=
  continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).prodMk
      ((continuous_apply j).comp ((continuous_apply i).comp
        ((centralizerInsert_continuous K n S).comp continuous_snd)))

end
end Matrices

namespace Matrices
open NumberField MeasureTheory Filter Set Topology IsDedekindDomain Prescribed
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 K)))
attribute [local instance] centralizerPlaces_countable centralizer_matrix_borel
  centralizer_matrix_lc centralizer_matrix_sc

def CentralizerTame (φ : Rect n n (AdeleRing (𝓞 K) K) → ℝ≥0∞) : Prop :=
  ∀ (A : Rect n n (InfiniteAdeleRing K)) (X Y : Rect n n (FinRing K)),
    X ∈ centralizerAdditiveTail K n S → Y ∈ centralizerAdditiveTail K n S →
    centralizerFiniteProject K n S X = centralizerFiniteProject K n S Y →
    φ (fun i j => (A i j,X i j)) = φ (fun i j => (A i j,Y i j))

set_option maxHeartbeats 850000 in
theorem centralizer_tame_integral (φ : Rect n n (AdeleRing (𝓞 K) K) → ℝ≥0∞)
    (hφ : Measurable φ) (ht : CentralizerTame S φ) :
    (∫⁻ z, φ (centralizerExpand K n S z) ∂centralizerFullGridHaar K n S) ≤
      adelicSqrtDiscr K ^ (n^2) *
        ∫⁻ X, φ X ∂additiveGrid (Fin n) (Fin n) (additiveAdeleHaar (𝓞 K) K) := by
  let μ := additiveGrid (Fin n) (Fin n) (additiveArchHaar K)
  let ν := additiveGrid (Fin n) (Fin n) (additiveFiniteHaar (𝓞 K) K)
  let ρ := additiveGrid (Fin n) (Fin n) ((additiveArchHaar K).prod (additiveFiniteHaar (𝓞 K) K))
  let p := fun x : Rect n n (InfiniteAdeleRing K) × Rect n n (FinRing K) =>
    (fun i j => (x.1 i j,x.2 i j) : Rect n n (AdeleRing (𝓞 K) K))
  have hp : MeasurePreserving p (μ.prod ν) ρ :=
    additive_join _ _ _ _ (MeasurePreserving.id _)
  have he : adelicSqrtDiscr K ^ (n^2) •
      additiveGrid (Fin n) (Fin n) (additiveAdeleHaar (𝓞 K) K) = ρ := by
    unfold additiveAdeleHaar
    erw [additive_grid_scale (Fin n) (Fin n) ((additiveArchHaar K).prod (additiveFiniteHaar (𝓞 K) K)) _ (ENNReal.inv_ne_top.mpr (adelicSqrtDiscr_ne_zero K)),
      Fintype.card_fin,pow_two,smul_smul,←mul_pow,ENNReal.mul_inv_cancel (adelicSqrtDiscr_ne_zero K) (adelicSqrtDiscr_ne_top K)]
    simp [ρ]; exact one_smul _ _
  have hP := (MeasurePreserving.id μ).prod (centralizerFiniteProject_preserving K n S)
  have hh : Measurable (fun z => φ (centralizerExpand K n S z)) :=
    hφ.comp (centralizerExpand_continuous K n S).measurable
  have he' := congrArg (fun m => ∫⁻ X, φ X ∂m) he
  rw [lintegral_smul_measure,smul_eq_mul] at he'
  erw [he',←hp.lintegral_comp hφ,centralizerFullGridHaar,
      ←hP.lintegral_comp hh]
  let H := (centralizerAdditiveTail K n S : Set (Rect n n (FinRing K)))
  have hH : MeasurableSet H := by
    change MeasurableSet {x : Rect n n (FinRing K) | ∀ i j v, v ∉ S → x i j v ∈ v.adicCompletionIntegers K}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        (Valued.isOpen_valuationSubring (v.adicCompletion K)).measurableSet.preimage
          ((RestrictedProduct.continuous_eval v).comp ((continuous_apply j).comp
            (continuous_apply i))).measurable
  rw [lintegral_prod _ (by exact (hh.comp hP.measurable).aemeasurable),
    lintegral_prod _ (by exact (hφ.comp hp.measurable).aemeasurable)]
  apply lintegral_mono
  intro A
  apply le_trans _ (lintegral_mono_set (Set.subset_univ H) |>.trans_eq (by rw [Measure.restrict_univ]))
  apply setLIntegral_mono' hH
  intro X hx
  exact le_of_eq (ht A _ X (centralizerInsert_mem K n S _) hx
    (centralizerFiniteProject_insert K n S _))

end
end Matrices

namespace Matrices
open NumberField MeasureTheory Filter Set Topology IsDedekindDomain Prescribed
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
attribute [local instance] centralizerPlaces_countable centralizer_matrix_borel
  centralizer_matrix_lc centralizer_matrix_sc

theorem centralizer_tame_eq {X : ℝ} {φ : Rect n n (AdeleRing (𝓞 K) K) → ℝ≥0∞}
    (ht : CentralizerTame (centralizerPlaces K X) φ) (g : AdelicGL K n)
    (hg : g ∈ centralizerTail K n X) :
    φ (fun i j => g.val i j) =
      φ (centralizerExpand K n (centralizerPlaces K X) (centralizerEntries _ g)) := by
  let S := centralizerPlaces K X
  have hh : (fun i j => (g.val i j).2) ∈ centralizerAdditiveTail K n S :=
    fun i j v hv => (hg v (not_le.mp (fun h => hv ((mem_centralizerPlaces v X).mpr h)))).1 i j
  exact ht (fun i j => (g.val i j).1) _ _ hh
    (centralizerInsert_mem K n S (centralizerEntries S g).2)
    (centralizerFiniteProject_insert K n S (centralizerEntries S g).2).symm

theorem centralizer_tame_square_eventually {L : ℝ} (hL : 0 < L) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K]
      (n : ℕ) (h : AdelicGL K n) (A B C : ℝ),
      max C (C*(n*Module.finrank ℚ K:ℕ)+A+2*B) ≤ L →
      adelicAdditiveModule h ≤ T^B →
      ∀ φ : Rect n n (AdeleRing (𝓞 K) K) → ℝ≥0∞,
      Measurable φ →
      (∀ g : AdelicGL K n, φ (fun i j => g.val i j) ≠ 0 → CentralizerSupport g T A C) →
      CentralizerTame (centralizerPlaces K (T^L)) φ →
      (∫⁻ z, φ z ∂additiveGrid (Fin n) (Fin n) (additiveAdeleHaar (𝓞 K) K)) ≤ 1 →
    ∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)},
       ENNReal.ofReal (adelicAdditiveModule g / adelicAdditiveModule h)^n *
         (∑' z : GL (Fin n) K, φ (g * principalGLMap (𝓞 K) K n z * h⁻¹).val) ∂canonicalAdelicHaar K n ≤
      adelicSqrtDiscr K ^ (n^2) * ENNReal.ofReal ((2*L*Real.log T)^(6*Module.finrank ℚ K*n)) := by
  filter_upwards [centralizer_square_eventually.{0} hL] with T hT
  intro K _ _ n h A B C hL' hh φ hφ hs ht hi
  let S := centralizerPlaces K (T^L)
  have hc : Continuous (fun g : AdelicGL K n => (fun i j => g.val i j)) :=
    (show Continuous (fun g : AdelicGL K n => g.val) from Units.continuous_val)
  apply hT K n h A B C hL' hh (fun g => φ g.val) (fun z => φ (centralizerExpand K n S z))
    (hφ.comp hc.measurable) (hφ.comp (centralizerExpand_continuous K n S).measurable)
    hs (fun g hg => (centralizer_tame_eq ht g hg).le)
  exact (centralizer_tame_integral S φ hφ ht).trans ((mul_le_mul_right hi _).trans_eq (mul_one _))

end
end Matrices
