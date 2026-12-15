module

public import Matrices.CentralizerCoordinates
public import Matrices.AdelicAdditiveJoin
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Matrices.PrescribedIntertwiner
public import Matrices.PrescribedProjection

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

abbrev Rect (a b : ℕ) (R : Type) := Fin a → Fin b → R

def rectCurry (a b : ℕ) (R : Type) [AddCommGroup R] :
    (Fin (a*b) → R) ≃+ Rect a b R where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i j; simp
  map_add' _ _ := rfl

def splitPair (I J R : Type) [AddCommGroup R] :
    (I ⊕ J → R) ≃+ (I → R) × (J → R) where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun y := Sum.elim y.1 y.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

abbrev splitIndex (K : Type) [Field K] [NumberField K] (a b d : ℕ) :=
  Fin (a*b*finrank ℚ K) ⊕ Fin d

def ratRectCoords (K : Type) [Field K] [NumberField K] (a b : ℕ) :
    (Fin (a*b*finrank ℚ K) → ℚ) ≃+ Rect a b K :=
  (rationalCoords (finProdFinEquiv.symm : Fin (a*b*finrank ℚ K) ≃
    Fin (a*b) × FiniteIndex K)).toAddEquiv.trans (rectCurry a b K)

def fullRectCoords (K : Type) [Field K] [NumberField K] (a b : ℕ) :
    (Fin (a*b*finrank ℚ K) → RatAdele) ≃+ Rect a b (AdeleRing (𝓞 K) K) :=
  (fullCoords (finProdFinEquiv.symm : Fin (a*b*finrank ℚ K) ≃
    Fin (a*b) × FiniteIndex K)).trans (rectCurry a b _)

def ratSplitCoords (K : Type) [Field K] [NumberField K] (a b d : ℕ) :
    (splitIndex K a b d → ℚ) ≃+ Rect a b K × (Fin d → ℚ) :=
  (splitPair _ _ ℚ).trans ((ratRectCoords K a b).prodCongr (AddEquiv.refl _))

def fullSplitCoords (K : Type) [Field K] [NumberField K] (a b d : ℕ) :
    (splitIndex K a b d → RatAdele) ≃+ Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele) :=
  (splitPair _ _ RatAdele).trans ((fullRectCoords K a b).prodCongr (AddEquiv.refl _))

variable {K : Type} [Field K] [NumberField K] {a b d : ℕ}

theorem fullSplitCoords_diag (x : splitIndex K a b d → ℚ) :
    fullSplitCoords K a b d (ratDiag ∘ x) =
      (fun i j => algebraMap K (AdeleRing (𝓞 K) K) ((ratSplitCoords K a b d x).1 i j),
        ratDiag ∘ (ratSplitCoords K a b d x).2) := by
  apply Prod.ext
  · funext i j
    exact congrFun (fullCoords_diagonal (finProdFinEquiv.symm :
      Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K) (x ∘ Sum.inl)) (finProdFinEquiv (i,j))
  rfl

theorem fullSplitCoords_continuous : Continuous (fullSplitCoords K a b d) := by
  have hp : Continuous (fun x : splitIndex K a b d → RatAdele => x ∘ Sum.inl) :=
    continuous_pi fun i => continuous_apply (Sum.inl i)
  have hc := (fullCoords_continuous (finProdFinEquiv.symm :
      Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K)).comp
      hp
  exact (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (finProdFinEquiv (i,j))).comp hc).prodMk
    (continuous_pi fun j => continuous_apply (Sum.inr j))

theorem fullSplitCoords_symm_continuous : Continuous (fullSplitCoords K a b d).symm := by
  have hc : Continuous (fun x : Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele) =>
      (rectCurry a b _).symm x.1) :=
    continuous_pi fun k => (continuous_apply (finProdFinEquiv.symm k).2).comp
      ((continuous_apply (finProdFinEquiv.symm k).1).comp continuous_fst)
  have he := (fullCoords_symm_continuous (finProdFinEquiv.symm :
      Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K)).comp hc
  apply continuous_pi
  rintro (i|j)
  · exact (continuous_apply i).comp he
  exact (continuous_apply j).comp continuous_snd

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

abbrev RationalBlockSplit (K : Type) [Field K] [NumberField K] (a b d n m : ℕ) :=
  (Rect a b K × (Fin d → ℚ)) ≃+ Rect n m ℚ

variable (u : RationalBlockSplit K a b d n m)

def blockChange : (splitIndex K a b d → ℚ) ≃ₗ[ℚ] (Fin (n*m) → ℚ) :=
  let v := (ratSplitCoords K a b d).trans (u.trans (rectCurry n m ℚ).symm)
  { v with map_smul' := fun c x => v.toAddMonoidHom.toRatLinearMap.map_smul c x }

def blockLift :
    (Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) ≃+ Rect n m RatAdele :=
  (fullSplitCoords K a b d).symm.trans
    ((ratExtension (blockChange u)).trans (rectCurry n m RatAdele))

theorem blockLift_continuous : Continuous (blockLift u) := by
  have hc := (ratExtension_continuous (blockChange u)).comp fullSplitCoords_symm_continuous
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (finProdFinEquiv (i,j))).comp hc

theorem blockLift_symm_continuous : Continuous (blockLift u).symm := by
  have hc : Continuous (rectCurry n m RatAdele).symm :=
    continuous_pi fun k => (continuous_apply (finProdFinEquiv.symm k).2).comp
      (continuous_apply (finProdFinEquiv.symm k).1)
  exact fullSplitCoords_continuous.comp ((ratExtension_continuous (blockChange u).symm).comp hc)

def splitDiag (y : Rect a b K × (Fin d → ℚ)) :
    Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele) :=
  (fun i j => algebraMap K (AdeleRing (𝓞 K) K) (y.1 i j),ratDiag ∘ y.2)

def rectDiag (y : Rect n m ℚ) : Rect n m RatAdele := fun i j => ratDiag (y i j)

theorem blockLift_diag (y : Rect a b K × (Fin d → ℚ)) :
    blockLift u (splitDiag y) = rectDiag (u y) := by
  obtain ⟨x,rfl⟩ := (ratSplitCoords K a b d).surjective y
  rw [show splitDiag (ratSplitCoords K a b d x) = fullSplitCoords K a b d (ratDiag ∘ x) from
    (fullSplitCoords_diag x).symm]
  rw [blockLift,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,AddEquiv.trans_apply,ratExtension_diag]
  funext i j
  change ratDiag (u (ratSplitCoords K a b d x) (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = ratDiag _
  rw [Equiv.symm_apply_apply]

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

abbrev rectRatLattice (n m : ℕ) := additiveCopies (Fin n) (ratVectorLattice (Fin m))

theorem rectRatLattice_mem (x : Rect n m RatAdele) :
    x ∈ rectRatLattice n m ↔ ∃ z, rectDiag z = x := by
  constructor
  · intro hx
    choose z hz using fun i => (ratVectorLattice_mem (x i)).mp (hx i)
    exact ⟨z,funext hz⟩
  rintro ⟨z,rfl⟩ i
  exact (ratVectorLattice_mem _).mpr ⟨_,rfl⟩

instance rectRatLattice_countable : Countable (rectRatLattice n m) := by
  let f (z : Rect n m ℚ) : rectRatLattice n m := ⟨_,(rectRatLattice_mem _).mpr ⟨z,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := (rectRatLattice_mem _).mp x.property
    exact ⟨z,Subtype.ext hz⟩
  exact hf.countable

abbrev splitLattice (K : Type) [Field K] [NumberField K] (a b d : ℕ) :=
  (additiveCopies (Fin a) (adelicVectorLattice K b)).prod (ratVectorLattice (Fin d))

theorem splitLattice_mem (x : Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) :
    x ∈ splitLattice K a b d ↔ ∃ z, splitDiag z = x := by
  constructor
  · intro hx
    choose z hz using fun i => (adelicVectorLattice_mem (x.1 i)).mp (hx.1 i)
    obtain ⟨v,hv⟩ := (ratVectorLattice_mem x.2).mp hx.2
    exact ⟨(z,v),Prod.ext (funext hz) hv⟩
  rintro ⟨z,rfl⟩
  exact ⟨fun i => (adelicVectorLattice_mem _).mpr ⟨z.1 i,rfl⟩,
    (ratVectorLattice_mem _).mpr ⟨z.2,rfl⟩⟩

instance ratRect_borel : BorelSpace (Rect n m RatAdele) := by
  have ha : BorelSpace (Fin m → RatAdele) := inferInstance
  have hb : SecondCountableTopology (Fin m → RatAdele) := inferInstance
  exact inferInstanceAs (BorelSpace (Fin n → Fin m → RatAdele))

theorem blockLift_preserving (u : RationalBlockSplit K a b d n m) :
    MeasurePreserving (blockLift u)
      ((additiveGrid (Fin a) (Fin b) (additiveAdeleHaar (𝓞 K) K)).prod
        (Measure.pi fun _ : Fin d => ratAdeleHaar)) (additiveGrid (Fin n) (Fin m) ratAdeleHaar) := by
  have hLC := finite_adeles_locallyCompact ℚ
  have ha : BorelSpace (Rect a b (AdeleRing (𝓞 K) K)) := inferInstance
  have hb : BorelSpace (Fin d → RatAdele) := inferInstance
  have hc : BorelSpace (Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) := inferInstance
  have hd : BorelSpace (Fin n → Fin m → RatAdele) := inferInstance
  have he : SecondCountableTopology (Fin n → Fin m → RatAdele) := inferInstance
  have hf : LocallyCompactSpace (Fin n → Fin m → RatAdele) := inferInstance
  have hg : Countable (additiveCopies (Fin n) (additiveCopies (Fin m) ratDiag.toAddMonoidHom.range)) := rectRatLattice_countable
  have h1 := (((centralizerUnitCell_adele K).pi (Fin b)).pi (Fin a)).prod
    (centralizerUnitCell_rat.pi (Fin d))
  have h2 := (centralizerUnitCell_rat.pi (Fin m)).pi (Fin n)
  have hl : (additiveGrid (Fin a) (Fin b) (additiveAdeleHaar (𝓞 K) K)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hr : (Measure.pi (fun _ : Fin d => ratAdeleHaar)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hp := Measure.prod.instIsAddHaarMeasure
    (additiveGrid (Fin a) (Fin b) (additiveAdeleHaar (𝓞 K) K)) (Measure.pi (fun _ : Fin d => ratAdeleHaar))
  have hq : (additiveGrid (Fin n) (Fin m) ratAdeleHaar).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  refine h1.preserving h2 (blockLift u) (blockLift_continuous u) (blockLift_symm_continuous u) ?_
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,rfl⟩ := (splitLattice_mem _).mp hz
    exact (rectRatLattice_mem _).mpr ⟨_,(blockLift_diag u a).symm⟩
  intro hx
  obtain ⟨v,rfl⟩ := (rectRatLattice_mem _).mp hx
  obtain ⟨z,rfl⟩ := u.surjective v
  exact ⟨_,(splitLattice_mem _).mpr ⟨z,rfl⟩,blockLift_diag u z⟩

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module Polynomial
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b n m : ℕ}
    (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K))
    (v : (Fin m → ℚ) ≃ₗ[ℚ] (Fin b → K))
    {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin m) (Fin m) ℚ}
    {f : ℚ[X]} (hf : f.Separable) (hB : aeval B f = 0) (hC : aeval C f = 0)
    (t : PowerBasis ℚ K)
    (hu : ∀ x,u (B *ᵥ x) = t.gen • u x)
    (hv : ∀ x,v (C *ᵥ x) = t.gen • v x)

abbrev splitDim (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ) :=
  finrank ℚ (LinearMap.range (sylvester B C))

def rangeCoordinates (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ) :
    (Fin (splitDim B C) → ℚ) ≃ₗ[ℚ] LinearMap.range (sylvester B C) :=
  (Module.finBasis ℚ _).equivFun.symm

include hu hv hf hB hC in
theorem exists_interSplit :
    ∃ U : RationalBlockSplit K a b (splitDim B C) n m,
      ∀ y, (U y : Matrix (Fin n) (Fin m) ℚ) =
        restrictEntries u v y.1 + (rangeCoordinates B C y.2).val := by
  let e := (LinearEquiv.ofInjective (restrictEntries u v) (restrictEntries_injective u v)).trans
    (LinearEquiv.ofEq _ _ (restrictEntries_range u v t hu hv))
  let p := (e.prodCongr (rangeCoordinates B C)).trans
    (Submodule.prodEquivOfIsCompl _ _ (sylvester_complement hf hB hC).symm)
  exact ⟨p.toAddEquiv,fun _ => rfl⟩

include hu hv in
theorem interSplit_projection
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ y, (U y : Matrix (Fin n) (Fin m) ℚ) =
        restrictEntries u v y.1 + (rangeCoordinates B C y.2).val) (y) :
    interProjection hf hB hC (U y) = restrictEntries u v y.1 := by
  rw [hU,interProjection,map_add,Submodule.projection_apply_right,add_zero]
  apply Submodule.projection_apply_of_mem_left
  rw [← restrictEntries_range u v t hu hv]
  exact ⟨_,rfl⟩

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

def blockDensity (u : RationalBlockSplit K a b d n m)
    (F : Rect n m RatAdele → ℝ≥0∞) (Y : Rect a b (AdeleRing (𝓞 K) K)) : ℝ≥0∞ :=
  ∫⁻ z, F (blockLift u (Y,z)) ∂Measure.pi (fun _ : Fin d => ratAdeleHaar)

theorem blockDensity_measurable (u : RationalBlockSplit K a b d n m)
    {F : Rect n m RatAdele → ℝ≥0∞} (hF : Measurable F) :
    Measurable (blockDensity u F) :=
  (hF.comp (blockLift_continuous u).measurable).lintegral_prod_right'

theorem blockDensity_integral (u : RationalBlockSplit K a b d n m)
    {F : Rect n m RatAdele → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Y, blockDensity u F Y ∂additiveGrid (Fin a) (Fin b) (additiveAdeleHaar (𝓞 K) K)) =
      ∫⁻ Z, F Z ∂additiveGrid (Fin n) (Fin m) ratAdeleHaar := by
  rw [← (blockLift_preserving u).lintegral_comp hF,
    lintegral_prod _ (by exact (hF.comp (blockLift_continuous u).measurable).aemeasurable)]
  rfl

theorem blockDensity_support (u : RationalBlockSplit K a b d n m)
    {F : Rect n m RatAdele → ℝ≥0∞} {Y : Rect a b (AdeleRing (𝓞 K) K)}
    (h : blockDensity u F Y ≠ 0) : ∃ z, F (blockLift u (Y,z)) ≠ 0 := by
  by_contra! h0
  exact h (by simp [blockDensity,h0])

end
end Matrices.Prescribed
