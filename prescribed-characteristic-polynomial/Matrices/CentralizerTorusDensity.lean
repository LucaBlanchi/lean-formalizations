module

public import Matrices.CentralizerSquareFinite
public import Matrices.AdelicAdditiveAdjacent
public import Matrices.AdelicAdditivePhysical

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

def shiftBlock (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ) :
    Matrix (Fin n) (Fin m) RatAdele →ₗ[RatAdele] Matrix (Fin n) (Fin m) RatAdele where
  toFun X := B.map ratDiag * X - X * C.map ratDiag
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul];abel
  map_smul' t X := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,smul_sub]

theorem shiftBlock_principal (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (Y : Matrix (Fin n) (Fin m) ℚ) :
    shiftBlock B C (Y.map ratDiag) = (-(sylvester B C Y)).map ratDiag := by
  change B.map ratDiag * Y.map ratDiag - Y.map ratDiag * C.map ratDiag =
    (-(Y*C-B*Y)).map ratDiag
  rw [neg_sub,Matrix.map_sub ratDiag (map_sub ratDiag),Matrix.map_mul,Matrix.map_mul]

variable (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ z, Matrix.of (U (0,z)) = (rangeCoordinates B C z).val)

include hU in
theorem blockLift_shift_principal (Y : Matrix (Fin n) (Fin m) ℚ) :
    ∃ z : Fin (splitDim B C) → ℚ,
      blockLift U (0,ratDiag ∘ z) = shiftBlock B C (Y.map ratDiag) := by
  obtain ⟨z,hz⟩ := (rangeCoordinates B C).surjective
    ⟨-(sylvester B C Y),Submodule.neg_mem _ (LinearMap.mem_range_self _ Y)⟩
  refine ⟨z,?_⟩
  have he : (((0 : Rect a b (AdeleRing (𝓞 K) K)),ratDiag ∘ z)) =
      splitDiag ((0:Rect a b K),z) := by
    refine Prod.ext ?_ rfl
    funext i j
    exact (map_zero _).symm
  rw [he,blockLift_diag,shiftBlock_principal]
  have hh : Matrix.of (U (0,z)) = -(sylvester B C Y) := by rw [hU,hz]
  exact congrArg rectDiag hh

include hU in
theorem blockLift_shift (Y : Matrix (Fin n) (Fin m) RatAdele) :
    ∃ z, blockLift U (0,z) = shiftBlock B C Y := by
  let I := Fin n × Fin m
  let L (k : I) := Matrix.single k.1 k.2 (1:ℚ)
  choose z hz using fun k => blockLift_shift_principal B C U hU (L k)
  have he : Y = ∑ k : I, Y k.1 k.2 • (L k).map ratDiag := by
    apply Matrix.ext;intro i j
    rw [Matrix.sum_apply,Finset.sum_eq_single (i,j)]
    · simp [L]
    · rintro ⟨r,s⟩ _ h
      by_cases hr : r = i
      · have hs : s ≠ j := by intro hh; exact h (Prod.ext hr hh)
        simp [L,hs]
      simp [L,hr]
    · simp
  refine ⟨∑ k : I,Y k.1 k.2 • (ratDiag ∘ z k),?_⟩
  have hs : ((0:Rect a b (AdeleRing (𝓞 K) K)), ∑ k : I,Y k.1 k.2 • (ratDiag ∘ z k)) =
      ∑ k : I, ((0:Rect a b (AdeleRing (𝓞 K) K)),Y k.1 k.2 • (ratDiag ∘ z k)) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  conv_rhs => rw [he,map_sum]
  rw [hs,map_sum]
  simp only [blockLift_comp_smul,hz,map_smul]
  rfl

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 650000

variable {K : Type} [Field K] [NumberField K] {a b n m : ℕ}

variable (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ z, Matrix.of (U (0,z)) = (rangeCoordinates B C z).val)

def torusShift : RectAdelic ℚ n m →+ (Fin (splitDim B C) → RatAdele) where
  toFun x := ((blockLift U).symm (shiftBlock B C (Matrix.of (physicalSplit x)))).2
  map_zero' := by
    have hz : Matrix.of (physicalSplit (0 : RectAdelic ℚ n m)) = 0 :=
      Matrix.ext fun _ _ => map_zero ratSplit
    rw [hz,map_zero]
    exact congrArg Prod.snd (map_zero (blockLift U).symm)
  map_add' x y := by
    have he : Matrix.of (physicalSplit (x+y)) =
        Matrix.of (physicalSplit x) + Matrix.of (physicalSplit y) :=
      Matrix.ext fun i j => map_add ratSplit (x i j) (y i j)
    rw [he,map_add]
    exact congrArg Prod.snd (map_add (blockLift U).symm _ _)

theorem torusShift_measurable : Measurable (torusShift B C U) := by
  have hc : Continuous (fun x : Rect n m RatAdele => shiftBlock B C (Matrix.of x)) :=
    (continuous_const.matrix_mul continuous_id).sub (continuous_id.matrix_mul continuous_const)
  exact (continuous_snd.comp (blockLift_symm_continuous U)).measurable.comp
    (hc.measurable.comp (physicalSplit_preserving n m).measurable)

include hU in
theorem torusShift_surjective : Function.Surjective (torusShift B C U) := by
  intro z
  obtain ⟨W,hw⟩ := blockLift_comp_range U (fun i => by rw [hU]; exact (rangeCoordinates B C i).property) z
  refine ⟨(-W).map ratSplit.symm,?_⟩
  have he : Matrix.of (physicalSplit ((-W).map ratSplit.symm)) = -W :=
    Matrix.ext fun i j => ratSplit.apply_symm_apply ((-W) i j)
  have hh : shiftBlock B C (-W) = Matrix.of (blockLift U (0,z)) := by
    rw [map_neg,←hw]
    exact neg_sub _ _
  change ((blockLift U).symm (shiftBlock B C (Matrix.of (physicalSplit ((-W).map ratSplit.symm))))).2 = _
  rw [he,hh]
  exact congrArg Prod.snd ((blockLift U).symm_apply_apply (0,z))

include hU in
theorem torusShift_diag (x : Matrix (Fin n) (Fin m) ℚ) :
    torusShift B C U (x.map (algebraMap ℚ RatA)) ∈ ratVectorLattice (Fin (splitDim B C)) := by
  obtain ⟨z,hz⟩ := blockLift_shift_principal B C U hU x
  have he : Matrix.of (physicalSplit (x.map (algebraMap ℚ RatA))) = x.map ratDiag :=
    Matrix.ext fun _ _ => ratSplit_principal _
  apply (ratVectorLattice_mem _).mpr
  refine ⟨z,?_⟩
  change _ = ((blockLift U).symm (shiftBlock B C (Matrix.of
    (physicalSplit (x.map (algebraMap ℚ RatA)))))).2
  rw [he]
  exact congrArg Prod.snd (((blockLift U).symm_apply_apply _).symm.trans
    (congrArg (blockLift U).symm hz))

include hU in
theorem torusShift_apply (x : RectAdelic ℚ n m) :
    blockLift U (0,torusShift B C U x) = shiftBlock B C (Matrix.of (physicalSplit x)) := by
  obtain ⟨z,hz⟩ := blockLift_shift B C U hU (Matrix.of (physicalSplit x))
  have he : z = torusShift B C U x :=
    congrArg Prod.snd (((blockLift U).symm_apply_apply _).symm.trans
      (congrArg (blockLift U).symm hz))
  exact he ▸ hz

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

def rectPrincipal (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℚ →+ RectAdelic ℚ n m where
  toFun x := x.map (algebraMap ℚ RatA)
  map_zero' := Matrix.map_zero _ (map_zero _)
  map_add' := Matrix.map_add _ (map_add _)

theorem rectPrincipal_exact (n m : ℕ) :
    ExactCell (rectPrincipal n m).range (adelicRectCell ℚ n m) := by
  let Γ := additiveCopies (Fin n)
    (additiveCopies (Fin m) (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ))
  have he : (rectPrincipal n m).range = Γ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact fun i j => ⟨y i j,rfl⟩
    · intro hx
      choose y hy using hx
      exact ⟨Matrix.of y,by apply Matrix.ext;intro i j;exact hy i j⟩
  rw [he]
  exact exactCell_product (Fin n)
    (exactCell_product (Fin m) (additive_adele_exact (𝓞 ℚ) ℚ))

def ratVectorEquiv (d : ℕ) : (Fin d → ℚ) ≃ ratVectorLattice (Fin d) :=
  Equiv.ofBijective
    (fun z => ⟨_,(ratVectorLattice_mem _).mpr ⟨z,rfl⟩⟩)
    ⟨fun _ _ h => funext fun i => ratDiag.injective (congrFun (congrArg Subtype.val h) i),
      fun z => by
        obtain ⟨x,hx⟩ := (ratVectorLattice_mem _).mp z.property
        exact ⟨x,Subtype.ext hx⟩⟩

theorem rectTorus_average (r : RectAdelic ℚ n m →+ (Fin d → RatAdele))
    (hr : Measurable r) (hs : Function.Surjective r)
    (hΓ : ∀ x : Matrix (Fin n) (Fin m) ℚ, r (rectPrincipal n m x) ∈ ratVectorLattice (Fin d))
    {f : (Fin d → RatAdele) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in adelicRectCell ℚ n m, ∑' z : Fin d → ℚ,
      f ((ratDiag ∘ z) + r x) ∂rectHaar ℚ n m) =
      ∫⁻ y, f y ∂Measure.pi (fun _ : Fin d => ratAdeleHaar) := by
  obtain ⟨T,ht,hm,hu⟩ := centralizerUnitCell_rat.pi (Fin d)
  have hcM : Countable (Matrix (Fin n) (Fin m) ℚ) := inferInstanceAs (Countable (Fin n → Fin m → ℚ))
  have hc : Countable (rectPrincipal n m).range := by
    exact Set.countable_range (rectPrincipal n m)
  have ha : MeasurableAdd₂ (RectAdelic ℚ n m) :=
    inferInstanceAs (MeasurableAdd₂ (Fin n → Fin m → RatA))
  refine Eq.trans ?_ ((rectPrincipal_exact n m).torus_periodization
    (adelicRectCell_measurable ℚ n m) (adelicRectCell_volume ℚ n m)
    ht hm hu r hr hs (by rintro _ ⟨y,rfl⟩; exact hΓ y) hf)
  apply lintegral_congr
  intro x
  exact (ratVectorEquiv d).tsum_eq (fun z => f (z.val + r x))

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b n m : ℕ}

variable (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ z, Matrix.of (U (0,z)) = (rangeCoordinates B C z).val)

def diagonalMatrix (M : Rect a b K) : Rect a b (AdeleRing (𝓞 K) K) :=
  fun i j => algebraMap K (AdeleRing (𝓞 K) K) (M i j)

theorem physicalSplit_map (Z : Matrix (Fin n) (Fin m) ℚ) :
    Matrix.of (physicalSplit (Z.map (algebraMap ℚ RatA))) = Z.map ratDiag :=
  Matrix.ext fun i j => ratSplit_principal (Z i j)

include hU in
theorem torusPoint (M : Rect a b K) (z : Fin (splitDim B C) → ℚ)
    (x : RectAdelic ℚ n m) :
    physicalSplit (((Matrix.of (U (M,0))) + (rangeCoordinates B C z).val).map
      (algebraMap ℚ RatA) - x * C.map (algebraMap ℚ RatA) + B.map (algebraMap ℚ RatA) * x) =
      blockLift U (diagonalMatrix M,(ratDiag ∘ z)+torusShift B C U x) := by
  have he : (diagonalMatrix M,(ratDiag ∘ z)+torusShift B C U x) =
      splitDiag (M,z) + (0,torusShift B C U x) := by
    refine Prod.ext ?_ rfl
    exact (add_zero _).symm
  rw [he,map_add,blockLift_diag,torusShift_apply B C U hU]
  have hm : Matrix.of (U (M,z)) = Matrix.of (U (M,0)) + (rangeCoordinates B C z).val := by
    have hh := map_add U (M,0) (0,z)
    rw [show (M,(0 : Fin (splitDim B C) → ℚ)) + (0,z) = (M,z) by simp] at hh
    rw [hh,←hU]
    rfl
  apply Matrix.of.injective
  rw [←hm]
  change (((Matrix.of (U (M,z))).map (algebraMap ℚ RatA) - x * C.map (algebraMap ℚ RatA)
    + B.map (algebraMap ℚ RatA) * x).map ratSplit.toRingHom) = _
  rw [Matrix.map_add ratSplit.toRingHom (map_add _),
    Matrix.map_sub ratSplit.toRingHom (map_sub _),Matrix.map_mul,Matrix.map_mul]
  change Matrix.of (physicalSplit ((Matrix.of (U (M,z))).map (algebraMap ℚ RatA))) -
    Matrix.of (physicalSplit x) * Matrix.of (physicalSplit (C.map (algebraMap ℚ RatA))) +
    Matrix.of (physicalSplit (B.map (algebraMap ℚ RatA))) * Matrix.of (physicalSplit x) = _
  rw [physicalSplit_map,physicalSplit_map,physicalSplit_map]
  change _ = (Matrix.of (U (M,z))).map ratDiag +
    (B.map ratDiag * Matrix.of (physicalSplit x) - Matrix.of (physicalSplit x) * C.map ratDiag)
  abel

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b n m : ℕ}

variable (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ z, Matrix.of (U (0,z)) = (rangeCoordinates B C z).val)

include hU in
theorem torus_density (M : Rect a b K) (z₀ : Fin (splitDim B C) → ℚ)
    {F : Rect n m RatAdele → ℝ≥0∞} (hF : Measurable F) :
    adjacentMean B C (U (M,z₀)) (F ∘ physicalSplit) =
      blockDensity U F (diagonalMatrix M) := by
  let k := splitDim B C
  let r := torusShift B C U
  let V := LinearMap.range (sylvester B C)
  let G := fun z : Fin k → RatAdele => F (blockLift U (diagonalMatrix M,z))
  have hg : Measurable G :=
    hF.comp ((blockLift_continuous U).comp (continuous_const.prodMk continuous_id)).measurable
  have hr := torusShift_measurable B C U
  have hs := torusShift_surjective B C U hU
  have hd := torusShift_diag B C U hU
  refine Eq.trans ?_ (rectTorus_average r hr hs hd hg)
  let v : (Fin k → ℚ) ≃ V :=
    (rangeCoordinates B C).toEquiv.trans (Equiv.subRight (rangeCoordinates B C z₀))
  unfold adjacentMean
  rw [←v.tsum_eq,lintegral_tsum (f:=fun (z : Fin k → ℚ) (x : RectAdelic ℚ n m) => F (blockLift U (diagonalMatrix M,(ratDiag ∘ z)+r x))) (fun z => (hg.comp ((measurable_const_add _).comp hr)).aemeasurable)]
  apply tsum_congr
  intro z
  apply lintegral_congr
  intro x
  have he : Matrix.of (U (M,z₀)) + (v z).val =
      Matrix.of (U (M,0)) + (rangeCoordinates B C z).val := by
    have hh := map_add U (M,0) (0,z₀)
    rw [show (M,(0 : Fin (splitDim B C) → ℚ)) + (0,z₀) = (M,z₀) by simp] at hh
    have hh' : Matrix.of (U (M,z₀)) = Matrix.of (U (M,0)) + (rangeCoordinates B C z₀).val := by
      rw [hh,←hU]; rfl
    rw [hh']
    change _ + ((rangeCoordinates B C z).val - (rangeCoordinates B C z₀).val) = _
    abel
  dsimp only [Function.comp_apply]
  erw [he,torusPoint B C U hU]

end
end Matrices.Prescribed
