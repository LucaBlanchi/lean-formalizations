module

public import Matrices.CentralizerTorusDensity
public import Matrices.CentralizerSquareFinite
public import Matrices.CentralizerSquareSupport
public import Matrices.AdelicAdditiveSquareFrame

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K) (f : Fin m ≃ Fin b × FiniteIndex K)

def fullScalar (K : Type) [Field K] [NumberField K] (t : RatAdele) :
    AdeleRing (𝓞 K) K :=
  ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (t.1 • 1), finiteExtensionMap K t.2)

theorem fullCoords_smul (t : RatAdele) (z : Fin n → RatAdele) :
    fullCoords e (t • z) = fullScalar K t • fullCoords e z := by
  funext j
  apply Prod.ext
  · let w := ((coordPlaces K a).trans (extendedCoordinates (rationalCoords e)).symm).symm
    let u := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
    let z' := fun i => (z i).1
    change u (w (t.1 • z') j) = u (t.1 • 1) * u (w z' j)
    rw [map_smul, Pi.smul_apply, ← map_mul, smul_mul_assoc, one_mul]
  exact congrFun ((finiteCoords e).smul t.2 (fun i => (z i).2)) j

theorem rat_sum_coordinates (x : Fin n → RatAdele) :
    ∑ i, x i • (ratDiag ∘ (Pi.single i (1:ℚ))) = x := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h.symm]
  · simp

theorem fullCoords_restrict (X : Matrix (Fin a) (Fin b) K) (z : Fin m → RatAdele) :
    fullCoords e ((restrictEntries (rationalCoords e) (rationalCoords f) X).map ratDiag *ᵥ z) =
      X.map (algebraMap K (AdeleRing (𝓞 K) K)) *ᵥ fullCoords f z := by
  let R := restrictEntries (rationalCoords e) (rationalCoords f) X
  have aux (v : Fin m → ℚ) :
      fullCoords e (R.map ratDiag *ᵥ (ratDiag ∘ v)) =
        X.map (algebraMap K (AdeleRing (𝓞 K) K)) *ᵥ fullCoords f (ratDiag ∘ v) := by
    have hr : R.map ratDiag *ᵥ (ratDiag ∘ v) = fun i => ratDiag ((R *ᵥ v) i) :=
      funext fun i => (ratDiag.map_mulVec R v i).symm
    rw [hr,fullCoords_diagonal,show (ratDiag ∘ v) = fun i => ratDiag (v i) from rfl,
      fullCoords_diagonal,restrictEntries_mulVec]
    exact funext fun i => (algebraMap K (AdeleRing (𝓞 K) K)).map_mulVec X (rationalCoords f v) i
  change fullCoords e (R.map ratDiag *ᵥ z) = _
  rw [←rat_sum_coordinates z]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul,map_sum,fullCoords_smul,aux]

theorem first_split_at (U : RationalBlockSplit K a b d n m)
    (x : Fin (a*b*finrank ℚ K) → RatAdele) :
      blockLift U (fullRectCoords K a b x,0) =
        ∑ i, x i • rectDiag (U (ratRectCoords K a b (Pi.single i 1),0)) := by
  let L : (Fin (a*b*finrank ℚ K) → RatAdele) →+ Rect n m RatAdele :=
    { toFun := fun x => blockLift U (fullRectCoords K a b x,0)
      map_zero' := by rw [map_zero]; exact map_zero (blockLift U)
      map_add' := fun x y => by
        rw [map_add,show (fullRectCoords K a b x + fullRectCoords K a b y,(0:Fin d → RatAdele)) =
          (fullRectCoords K a b x,0) + (fullRectCoords K a b y,0) by simp,map_add] }
  have hs (c : RatAdele) (x : Fin (a*b*finrank ℚ K) → RatAdele) :
      L (c • x) = c • L x := by
    have he (y : Fin (a*b*finrank ℚ K) → RatAdele) :
        (fullSplitCoords K a b d).symm (fullRectCoords K a b y,0) =
          Sum.elim y (fun _ => 0) := by
      funext i;cases i with
      | inl i => exact congrFun ((fullRectCoords K a b).symm_apply_apply y) i
      | inr i => rfl
    have ht : (Sum.elim (c • x) (fun _ : Fin d => (0:RatAdele))) = c • Sum.elim x (fun _ => 0) := by
      funext i; cases i <;> simp
    have hr (z : splitIndex K a b d → RatAdele) :
        ratExtension (blockChange U) (c • z) = c • ratExtension (blockChange U) z :=
      Matrix.mulVec_smul ((LinearMap.toMatrix' (blockChange U).toLinearMap).map ratDiag) c z
    simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,blockLift,AddEquiv.trans_apply,he,ht,hr]
    rfl
  have hd (x : Fin (a*b*finrank ℚ K) → ℚ) :
      L (ratDiag ∘ x) = rectDiag (U (ratRectCoords K a b x,0)) := by
    rw [←blockLift_diag]
    apply congrArg (blockLift U)
    apply Prod.ext
    · funext i j
      exact congrFun (fullCoords_diagonal (finProdFinEquiv.symm :
        Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K) x) (finProdFinEquiv (i,j))
    funext j
    exact (map_zero ratDiag).symm
  have hh := congrArg L (rat_sum_coordinates x)
  simp only [map_sum,hs,hd] at hh
  exact hh.symm

theorem fullRect_at (x : Fin (a*b*finrank ℚ K) → RatAdele) :
    Matrix.of (fullRectCoords K a b x) =
    ∑ i, fullScalar K (x i) •
      (Matrix.of (ratRectCoords K a b (Pi.single i 1))).map
        (algebraMap K (AdeleRing (𝓞 K) K)) := by
  let e := (finProdFinEquiv.symm : Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K)
  have he (v : Fin (a*b*finrank ℚ K) → ℚ) :
      fullCoords e (ratDiag ∘ v) = adelicDiagonalVector (rationalCoords e v) :=
    fullCoords_diagonal e v
  have hh := congrArg (fullCoords e) (rat_sum_coordinates x)
  simp only [map_sum,fullCoords_smul,he] at hh
  ext i j
  rw [Matrix.sum_apply]
  have hi := congrFun hh.symm (finProdFinEquiv (i,j))
  rw [Finset.sum_apply] at hi
  exact hi

theorem blockLift_mulVec (U : RationalBlockSplit K a b d n m)
    (hu : ∀ X, Matrix.of (U (X,0)) = restrictEntries (rationalCoords e) (rationalCoords f) X)
    (Y : Rect a b (AdeleRing (𝓞 K) K)) (z : Fin m → RatAdele) :
    fullCoords e (Matrix.of (blockLift U (Y,0)) *ᵥ z) = Matrix.of Y *ᵥ fullCoords f z := by
  obtain ⟨x,rfl⟩ := (fullRectCoords K a b).surjective Y
  have hm : Matrix.of (blockLift U (fullRectCoords K a b x,0)) =
      ∑ i, x i • (restrictEntries (rationalCoords e) (rationalCoords f)
        (ratRectCoords K a b (Pi.single i 1))).map ratDiag := by
    rw [first_split_at]
    apply Matrix.ext; intro i j
    rw [Matrix.sum_apply,Matrix.of_apply,Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hu]
    rfl
  rw [hm,fullRect_at]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,map_sum,fullCoords_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => fullScalar K (x i) • v)
    (fullCoords_restrict e f (ratRectCoords K a b (Pi.single i 1)) z)

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K) (f : Fin m ≃ Fin b × FiniteIndex K)

def layerMatrix : LayerGroup n →* Matrix (Fin n) (Fin n) RatAdele where
  toFun g := (matrixProductRingEquiv ℝ (FinRing ℚ) n).symm (g.1.val,g.2.val)
  map_one' := map_one (matrixProductRingEquiv ℝ (FinRing ℚ) n).symm
  map_mul' g h := map_mul (matrixProductRingEquiv ℝ (FinRing ℚ) n).symm
    (g.1.val,g.2.val) (h.1.val,h.2.val)

theorem layerMatrix_action (s : AdelicGL K a) (z : Fin n → RatAdele) :
    fullCoords e (layerMatrix (layerAction e s) *ᵥ z) = s.val *ᵥ fullCoords e z := by
  let G := layerAction e s
  let P := adelicGLProduct K a s
  let u := archCoordinates (rationalCoords e)
  let v := finiteCoords e
  have ha : u.symm (G.1.val *ᵥ (Prod.fst ∘ z)) = P.1.val *ᵥ u.symm (Prod.fst ∘ z) := by
    apply u.injective
    rw [AddEquiv.apply_symm_apply,archCoordinates_mulVec,AddEquiv.apply_symm_apply]
    rfl
  have hf : v.u (G.2.val *ᵥ (Prod.snd ∘ z)) = P.2.val *ᵥ v.u (Prod.snd ∘ z) :=
    v.matrix_apply P.2.val _
  funext i
  apply Prod.ext
  · have hh : (Prod.fst ∘ (layerMatrix G *ᵥ z)) = G.1.val *ᵥ (Prod.fst ∘ z) :=
      funext fun j => (RingHom.fst ℝ (FinRing ℚ)).map_mulVec (layerMatrix G) z j
    change u.symm (Prod.fst ∘ (layerMatrix G *ᵥ z)) i = _
    rw [hh,ha]
    exact ((RingHom.fst (InfiniteAdeleRing K) (FinRing K)).map_mulVec s.val (fullCoords e z) i).symm
  have hh : (Prod.snd ∘ (layerMatrix G *ᵥ z)) = G.2.val *ᵥ (Prod.snd ∘ z) :=
    funext fun j => (RingHom.snd ℝ (FinRing ℚ)).map_mulVec (layerMatrix G) z j
  change v.u (Prod.snd ∘ (layerMatrix G *ᵥ z)) i = _
  rw [hh,hf]
  exact ((RingHom.snd (InfiniteAdeleRing K) (FinRing K)).map_mulVec s.val (fullCoords e z) i).symm

theorem layerMatrix_comm (s : AdelicGL K a) (B : Matrix (Fin n) (Fin n) ℚ)
    (θ : K) (hB : ∀ z, rationalCoords e (B *ᵥ z) = θ • rationalCoords e z) :
    layerMatrix (layerAction e s) * B.map ratDiag = B.map ratDiag * layerMatrix (layerAction e s) := by
  have he : B = restrictEntries (rationalCoords e) (rationalCoords e) (θ • 1) := by
    apply Matrix.mulVec_injective
    funext z
    apply (rationalCoords e).injective
    rw [hB,restrictEntries_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hs : (θ • (1 : Matrix (Fin a) (Fin a) K)).map (algebraMap K (AdeleRing (𝓞 K) K)) =
      (algebraMap K (AdeleRing (𝓞 K) K) θ) • (1 : Matrix (Fin a) (Fin a) (AdeleRing (𝓞 K) K)) := by
    apply Matrix.ext; intro i j
    by_cases h : i = j <;> simp [h]
  apply Matrix.mulVec_injective
  funext z
  apply (fullCoords e).injective
  simp only [he,←Matrix.mulVec_mulVec, layerMatrix_action, fullCoords_restrict,hs,
    Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul]

def layerTransform (g : LayerGroup n) (h : LayerGroup m) : Rect n m RatAdele →+ Rect n m RatAdele where
  toFun Z := layerMatrix g * Matrix.of Z * layerMatrix h⁻¹
  map_zero' := by change layerMatrix g * (0 : Matrix (Fin n) (Fin m) RatAdele) * layerMatrix h⁻¹ = 0;rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' X Y := by
    change layerMatrix g * (Matrix.of X + Matrix.of Y) * layerMatrix h⁻¹ =
      layerMatrix g * Matrix.of X * layerMatrix h⁻¹ + layerMatrix g * Matrix.of Y * layerMatrix h⁻¹
    rw [Matrix.mul_add, Matrix.add_mul]

theorem layerTransform_first (U : RationalBlockSplit K a b d n m)
    (hu : ∀ X, Matrix.of (U (X,0)) = restrictEntries (rationalCoords e) (rationalCoords f) X)
    (s : AdelicGL K a) (t : AdelicGL K b) (Y : Rect a b (AdeleRing (𝓞 K) K)) :
    layerTransform (layerAction e s) (layerAction f t) (blockLift U (Y,0)) =
      blockLift U (s.val * Matrix.of Y * t.inv,0) := by
  change layerMatrix (layerAction e s) * Matrix.of (blockLift U (Y,0)) *
    layerMatrix (layerAction f t)⁻¹ = Matrix.of (blockLift U (s.val * Matrix.of Y * t.inv,0))
  apply Matrix.mulVec_injective
  funext z
  apply (fullCoords e).injective
  rw [← map_inv,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,layerMatrix_action,
    blockLift_mulVec e f U hu,layerMatrix_action]
  refine Eq.trans ?_ (blockLift_mulVec e f U hu (s.val * Matrix.of Y * t.inv) z).symm
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rfl
end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem layerTransform_inverse (g : LayerGroup n) (h : LayerGroup m) (Z : Rect n m RatAdele) :
    layerTransform g⁻¹ h⁻¹ (layerTransform g h Z) = Z := by
  change layerMatrix g⁻¹ * (layerMatrix g * Matrix.of Z * layerMatrix h⁻¹) * layerMatrix h⁻¹⁻¹ =
    Matrix.of Z
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←map_mul,inv_mul_cancel,map_one,Matrix.one_mul,
    Matrix.mul_assoc,←map_mul,mul_inv_cancel,map_one,Matrix.mul_one]

theorem layerTransform_continuous (g : LayerGroup n) (h : LayerGroup m) :
    Continuous (layerTransform g h) :=
  by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun X : Rect n m RatAdele => (layerMatrix g * Matrix.of X * layerMatrix h⁻¹) i j)
    simp only [Matrix.mul_apply,Matrix.of_apply]
    fun_prop

variable (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (e : Fin n ≃ Fin a × FiniteIndex K) (f : Fin m ≃ Fin b × FiniteIndex K)
    (θ : K)
    (hB : ∀ z, rationalCoords e (B *ᵥ z) = θ • rationalCoords e z)
    (hC : ∀ z, rationalCoords f (C *ᵥ z) = θ • rationalCoords f z)
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ z, Matrix.of (U (0,z)) = (rangeCoordinates B C z).val)

include hU hB hC in
theorem layerTransform_second (s : AdelicGL K a) (t : AdelicGL K b)
    (z : Fin (splitDim B C) → RatAdele) :
    ∃ w, layerTransform (layerAction e s) (layerAction f t) (blockLift U (0,z)) =
      blockLift U (0,w) := by
  obtain ⟨W,hW⟩ := blockLift_comp_range U (B := B) (C := C)
    (fun z => by rw [hU]; exact (rangeCoordinates B C z).property) z
  let G := layerMatrix (layerAction e s)
  let H := layerMatrix (layerAction f t⁻¹)
  have hc : H * C.map ratDiag = C.map ratDiag * H := layerMatrix_comm f t⁻¹ C θ hC
  have hb : G * B.map ratDiag = B.map ratDiag * G := layerMatrix_comm e s B θ hB
  obtain ⟨w,hw⟩ := blockLift_shift B C U hU (-(G * W * H))
  refine ⟨w,?_⟩
  rw [hw]
  change G * Matrix.of (blockLift U (0,z)) * layerMatrix (layerAction f t)⁻¹ =
    B.map ratDiag * (-(G * W * H)) - (-(G * W * H)) * C.map ratDiag
  rw [← map_inv,←hW,Matrix.mul_neg,Matrix.neg_mul,neg_sub_neg,Matrix.mul_sub,Matrix.sub_mul]
  change G * (W * C.map ratDiag) * H - G * (B.map ratDiag * W) * H = _
  rw [←Matrix.mul_assoc G (B.map ratDiag),hb]
  simp only [Matrix.mul_assoc,hc]

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem layerTransform_equiv (U : RationalBlockSplit K a b d n m)
    (g : LayerGroup n) (h : LayerGroup m)
    (hi : ∀ z, ∃ w, layerTransform g h (blockLift U (0,z)) = blockLift U (0,w))
    (hj : ∀ z, ∃ w, layerTransform g⁻¹ h⁻¹ (blockLift U (0,z)) = blockLift U (0,w)) :
    ∃ L : (Fin d → RatAdele) ≃+ (Fin d → RatAdele), Continuous L ∧ Continuous L.symm ∧
      ∀ z, layerTransform g h (blockLift U (0,z)) = blockLift U (0,L z) := by
  let l (x : LayerGroup n) (y : LayerGroup m) (z : Fin d → RatAdele) :=
    ((blockLift U).symm (layerTransform x y (blockLift U (0,z)))).2
  have hc (x : LayerGroup n) (y : LayerGroup m) : Continuous (l x y) :=
    ((blockLift_symm_continuous U).comp ((layerTransform_continuous x y).comp
      ((blockLift_continuous U).comp (continuous_const.prodMk continuous_id)))).snd
  have he (x : LayerGroup n) (y : LayerGroup m)
      (hx : ∀ z, ∃ w, layerTransform x y (blockLift U (0,z)) = blockLift U (0,w)) (z) :
      layerTransform x y (blockLift U (0,z)) = blockLift U (0,l x y z) := by
    obtain ⟨w, hw⟩ := hx z
    simp only [l,hw,AddEquiv.symm_apply_apply]
  refine ⟨⟨⟨l g h,l g⁻¹ h⁻¹,?_,?_⟩,?_⟩,hc g h,hc g⁻¹ h⁻¹,he g h hi⟩
  · intro z
    have hh := he g⁻¹ h⁻¹ hj (l g h z)
    rw [←he g h hi z,layerTransform_inverse] at hh
    exact (congrArg Prod.snd ((blockLift U).injective hh)).symm
  · intro z
    have hh := he g h hi (l g⁻¹ h⁻¹ z)
    rw [←he g⁻¹ h⁻¹ hj z,show layerTransform g h (layerTransform g⁻¹ h⁻¹ (blockLift U (0,z))) =
      blockLift U (0,z) by simpa using layerTransform_inverse g⁻¹ h⁻¹ (blockLift U (0,z))] at hh
    exact (congrArg Prod.snd ((blockLift U).injective hh)).symm
  intro x y
  change l g h (x+y) = l g h x + l g h y
  have hs : ((0:Rect a b (AdeleRing (𝓞 K) K)),x+y) = (0,x) + (0,y) := by simp
  simp only [l,hs,map_add,Prod.snd_add]
end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem physicalTest_transform (g G : LayerGroup n) (h H : LayerGroup m) (T : ℝ)
    (Z : Rect n m RatAdele) :
    physicalTest (g*G) (h*H) T Z = physicalTest g h T (layerTransform G H Z) := by
  have ha : physicalReal g h (layerTransform G H Z) = physicalReal (g*G) (h*H) Z := by
    let r := RingHom.fst ℝ (FinRing ℚ)
    change g.1.val * (layerMatrix G * Matrix.of Z * layerMatrix H⁻¹).map r * h.1.inv =
      (g.1.val * G.1.val) * (Matrix.of Z).map r * (H.1.inv * h.1.inv)
    rw [Matrix.map_mul,Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hf : physicalFinite g h (layerTransform G H Z) = physicalFinite (g*G) (h*H) Z := by
    let r := RingHom.snd ℝ (FinRing ℚ)
    change g.2.val * (layerMatrix G * Matrix.of Z * layerMatrix H⁻¹).map r * h.2.inv =
      (g.2.val * G.2.val) * (Matrix.of Z).map r * (H.2.inv * h.2.inv)
    rw [Matrix.map_mul,Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rfl
  simp only [physicalTest,Set.indicator,physicalRegion, Set.mem_ofPred_eq,ha,hf]
  congr 1

theorem blockDensity_transform (U : RationalBlockSplit K a b d n m)
    (G : LayerGroup n) (H : LayerGroup m)
    (hi : ∀ z, ∃ w, layerTransform G H (blockLift U (0,z)) = blockLift U (0,w))
    (hj : ∀ z, ∃ w, layerTransform G⁻¹ H⁻¹ (blockLift U (0,z)) = blockLift U (0,w)) :
    ∃ c : ℝ≥0∞, ∀ (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) (Y X),
      layerTransform G H (blockLift U (Y,0)) = blockLift U (X,0) →
      blockDensity U (physicalTest (g*G) (h*H) T) Y =
        c * blockDensity U (physicalTest g h T) X := by
  obtain ⟨L,hL,hI,hl⟩ := layerTransform_equiv U G H hi hj
  have hLC := finite_adeles_locallyCompact ℚ
  let μ := Measure.pi (fun _ : Fin d => ratAdeleHaar)
  have : (μ.map L).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ L hL hI
  let c := Measure.addHaarScalarFactor (μ.map L) μ
  have heq : μ.map L = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c,?_⟩
  intro g h T Y X hx
  let F (z : Fin d → RatAdele) := physicalTest g h T (blockLift U (X,z))
  have hm : Measurable F := (physicalTest_measurable g h T).comp
    ((blockLift_continuous U).measurable.comp (measurable_const.prodMk measurable_id))
  have hf (z) : physicalTest (g*G) (h*H) T (blockLift U (Y,z)) = F (L z) := by
    have hs (W : Rect a b (AdeleRing (𝓞 K) K)) (w : Fin d → RatAdele) :
        (W,w) = (W,0) + (0,w) := by simp
    rw [physicalTest_transform,hs Y z,map_add,map_add,hx,hl,←map_add,←hs]
  unfold blockDensity
  simp_rw [hf]
  change (∫⁻ z, F (L z) ∂μ) = (c:ℝ≥0∞) * ∫⁻ z, F z ∂μ
  rw [←lintegral_map hm hL.measurable,heq,lintegral_smul_measure]
  rfl
end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem physical_factor (U : RationalBlockSplit K a b d n m)
    (g G : LayerGroup n) (h H : LayerGroup m) (s : AdelicGL K a) (t : AdelicGL K b)
    {T : ℝ} (hT : 0 < T) (c : ℝ≥0∞)
    (hc : ∀ Y : RectAdelic K a b, blockDensity U (physicalTest (g*G) (h*H) T) Y =
        c * blockDensity U (physicalTest g h T) (s.val * Y * t.inv)) :
    c = physicalMass (g*G) (h*H) T * (adelicImageVolume s ^ b * (adelicImageVolume t)⁻¹ ^ a) *
      (physicalMass g h T)⁻¹ := by
  let F (Y : RectAdelic K a b) := blockDensity U (physicalTest g h T) Y
  have hm : Measurable F := blockDensity_measurable U (physicalTest_measurable g h T)
  have hh : Measurable (fun Y : RectAdelic K a b => F (s.val * Y * t.inv)) := by
    apply hm.comp
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    fun_prop
  have hv : (∫⁻ Y, F Y ∂rectHaar K a b) = physicalMass g h T :=
    (blockDensity_integral U (physicalTest_measurable g h T)).trans (physicalTest_integral g h T)
  have he : physicalMass (g*G) (h*H) T = c *
      (adelicImageVolume s⁻¹ ^ b * adelicImageVolume t ^ a * physicalMass g h T) := by
    calc
      _ = ∫⁻ Y : RectAdelic K a b, blockDensity U (physicalTest (g*G) (h*H) T) Y ∂rectHaar K a b :=
        ((blockDensity_integral U (physicalTest_measurable (g*G) (h*H) T)).trans
          (physicalTest_integral (g*G) (h*H) T)).symm
      _ = ∫⁻ Y, c * F (s.val * Y * t.inv) ∂rectHaar K a b := lintegral_congr hc
      _ = _ := by rw [lintegral_const_mul c hh, rect_scale_lintegral s t hm,hv]
  have hi : adelicImageVolume s⁻¹ ^ b * adelicImageVolume t ^ a *
      (adelicImageVolume s ^ b * (adelicImageVolume t)⁻¹ ^ a) = 1 := by
    rw [mul_mul_mul_comm,←mul_pow,←mul_pow,←adelicImageVolume_mul,inv_mul_cancel,
      adelicImageVolume_one,ENNReal.mul_inv_cancel (adelicImageVolume_ne_zero _) (adelicImageVolume_ne_top _),
      one_pow,one_pow,mul_one]
  rw [he]
  calc
    c = c * ((adelicImageVolume s⁻¹ ^ b * adelicImageVolume t ^ a) *
      (adelicImageVolume s ^ b * (adelicImageVolume t)⁻¹ ^ a)) *
        (physicalMass g h T * (physicalMass g h T)⁻¹) := by
          rw [hi,ENNReal.mul_inv_cancel (physicalMass_ne_zero g h hT)
            (physicalMass_ne_top g h T),mul_one,mul_one]
    _ = _ := by ac_rfl
end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b n m : ℕ}

variable (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin m) (Fin m) ℚ)
    (e : Fin n ≃ Fin a × FiniteIndex K) (f : Fin m ≃ Fin b × FiniteIndex K)
    (θ : K)
    (hB : ∀ z, rationalCoords e (B *ᵥ z) = θ • rationalCoords e z)
    (hC : ∀ z, rationalCoords f (C *ᵥ z) = θ • rationalCoords f z)
    (U : RationalBlockSplit K a b (splitDim B C) n m)
    (hU : ∀ y, (U y : Matrix (Fin n) (Fin m) ℚ) =
      restrictEntries (rationalCoords e) (rationalCoords f) y.1 + (rangeCoordinates B C y.2).val)

include hB hC hU in
theorem physical_adjacent_sum (g : LayerGroup n) (h : LayerGroup m)
    (s : AdelicGL K a) (t : AdelicGL K b) {T : ℝ} (hT : 0 < T) :
    (∑' M : RationalFrame K a b, adjacentMean B C (U (M.val,0))
      (physicalTest (g*layerAction e s) (h*layerAction f t) T ∘ physicalSplit)) =
    physicalMass (g*layerAction e s) (h*layerAction f t) T *
      rectangularSum s t (physicalDensity U g h T) := by
  have h1 (X) : Matrix.of (U (X,0)) = restrictEntries (rationalCoords e) (rationalCoords f) X := by
    exact (hU (X,0)).trans (by simp; rfl)
  have h2 (z) : Matrix.of (U (0,z)) = (rangeCoordinates B C z).val := by
    exact (hU (0,z)).trans (by erw [map_zero (restrictEntries (rationalCoords e) (rationalCoords f)),zero_add])
  let G := layerAction e s
  let H := layerAction f t
  have hs := layerTransform_second B C e f θ hB hC U h2
  obtain ⟨c,hc⟩ := blockDensity_transform U G H (hs s t) (by
    unfold G H
    rw [←map_inv,←map_inv]
    exact hs s⁻¹ t⁻¹)
  have hc' (Y : RectAdelic K a b) := hc g h T Y (s.val * Y * t.inv)
    (layerTransform_first e f U h1 s t Y)
  have he := physical_factor U g G h H s t hT c hc'
  unfold rectangularSum
  erw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro M
  refine (torus_density B C U h2 M.val 0 (physicalTest_measurable (g*G) (h*H) T)).trans ?_
  refine (hc' (Matrix.of (diagonalMatrix M.val))).trans ?_
  rw [he,mul_assoc,mul_assoc]
  rfl

include hB in
theorem physical_adjacent_square {f' : Fin m ≃ Fin a × FiniteIndex K}
    (hC' : ∀ z, rationalCoords f' (C *ᵥ z) = θ • rationalCoords f' z)
    (U' : RationalBlockSplit K a a (splitDim B C) n m)
    (hU' : ∀ y, (U' y : Matrix (Fin n) (Fin m) ℚ) =
      restrictEntries (rationalCoords e) (rationalCoords f') y.1 + (rangeCoordinates B C y.2).val)
    (g : LayerGroup n) (h : LayerGroup m) (s t : AdelicGL K a) {T : ℝ} (hT : 0 < T) :
    (∑' M : GL (Fin a) K, adjacentMean B C (U' (M.val,0))
      (physicalTest (g*layerAction e s) (h*layerAction f' t) T ∘ physicalSplit)) =
    physicalMass (g*layerAction e s) (h*layerAction f' t) T *
      (ENNReal.ofReal (adelicAdditiveModule s / adelicAdditiveModule t)^a *
          ∑' z : GL (Fin a) K, physicalDensity U' g h T
            (s * principalGLMap (𝓞 K) K a z * t⁻¹).val) := by
  have hh := physical_adjacent_sum B C e f' θ hB hC' U' hU' g h s t hT
  erw [rectangularSum_square s t (physicalDensity U' g h T),←squareFrameEquiv.tsum_eq] at hh
  exact hh

end
end Matrices.Prescribed
