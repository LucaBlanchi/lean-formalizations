module

public import Matrices.AdelicAdditiveArchDet
public import Matrices.CentralizerFiniteIntertwiner
public import Matrices.AdelicAdditiveRestrictionVolume
public import Matrices.CentralizerBlockDensity
public import Matrices.PrescribedProjection

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ}

theorem archCoordinates_diag (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K)) (x : Fin n → ℚ) :
    archCoordinates u (fun i => algebraMap K (InfiniteAdeleRing K) (u x i)) = fun i => (x i:ℝ) := by
  apply (extendedCoordinates u).injective
  have hh := extendedCoordinates_rat u x
  simp only [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] at hh
  exact ((extendedCoordinates u).apply_symm_apply _).trans hh.symm

theorem archField_dense (K : Type) [Field K] [NumberField K] :
    DenseRange (algebraMap K (InfiniteAdeleRing K)) := by
  let e := (finProdFinEquiv.symm : Fin (1*finrank ℚ K) ≃ Fin 1 × FiniteIndex K)
  let u := rationalCoords e
  have hr : DenseRange (fun x : Fin (1*finrank ℚ K) → ℚ => fun i => (x i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hc : Continuous (fun x => (archCoordinates u).symm x 0) :=
    (continuous_apply _).comp (archCoordinates_symm_continuous u)
  have hs : Function.Surjective (fun x => (archCoordinates u).symm x 0) :=
    fun y => ⟨archCoordinates u (fun _ => y),by simp⟩
  apply (hs.denseRange.comp hr hc).mono
  rintro _ ⟨x,rfl⟩
  refine ⟨u x 0,?_⟩
  change _ = (archCoordinates u).symm (fun i => (x i:ℝ)) 0
  rw [←archCoordinates_diag u x,AddEquiv.symm_apply_apply]

theorem archAction_det (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K)) (g : ArchAdelicGL K a) :
    additiveArchDet g = ENNReal.ofReal |(archAction u g).val.det| := by
  let G := (adelicGLProduct K a).symm (g,1)
  have he : adelicGLProduct K a G = (g,1) := (adelicGLProduct K a).apply_symm_apply _
  have hi : (adelicGLProduct K a G).2 ∈ IntegralFiniteGL K a := by
    rw [he]; exact (IntegralFiniteGL K a).one_mem
  have hh := (additiveArch_det G hi).symm.trans (adelicImageVolume_restrict u G)
  have h1 : finiteVolume (1 : FiniteAdelicGL K a) = 1 := by
    unfold finiteVolume
    simp only [Units.val_one,one_mulVec,Set.image_id']
    exact additiveFiniteUnit_mass K a
  rw [he, h1,mul_one] at hh
  exact hh

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ}

def archFirst (U : RationalBlockSplit K a a d n n) (X : Rect a a (InfiniteAdeleRing K)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (blockLift U (fun i j => (X i j,0),0) i j).1

theorem archFirst_continuous (U : RationalBlockSplit K a a d n n) :
    Continuous (archFirst U) := by
  have hh : Continuous (fun X : Rect a a (InfiniteAdeleRing K) =>
      blockLift U (fun i j => (X i j,0),0)) :=
    (blockLift_continuous U).comp
      ((continuous_pi fun i => continuous_pi fun j =>
        ((continuous_apply j).comp (continuous_apply i)).prodMk continuous_const).prodMk continuous_const)
  exact continuous_matrix fun i j => ((continuous_apply j).comp ((continuous_apply i).comp hh)).fst

set_option maxHeartbeats 850000 in
theorem blockLift_arch_component (U : RationalBlockSplit K a a d n n)
    (X : Rect a a (AdeleRing (𝓞 K) K)) :
    (Matrix.of fun i j => (blockLift U (X,0) i j).1) =
      archFirst U (fun i j => (X i j).1) := by
  have he : (((fun i j => ((X i j).1,0)),0) : Rect a a (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) =
      (X,0) - maskSplit (X,(0:Fin d → RatAdele)) := by
    apply Prod.ext
    · funext i j
      apply Prod.ext
      · exact (sub_zero (X i j).1).symm
      exact (sub_self (X i j).2).symm
    funext j
    exact (sub_self _).symm
  have hh := congrArg (blockLift U) he
  rw [map_sub,blockLift_mask] at hh
  apply Matrix.ext
  intro i j
  exact ((congrArg (fun M => (M i j).1) hh).trans (sub_zero (blockLift U (X,0) i j).1)).symm

theorem archFirst_principal (U : RationalBlockSplit K a a d n n) (x : Rect a a K) :
    archFirst U (fun i j => algebraMap K (InfiniteAdeleRing K) (x i j)) =
      (Matrix.of (U (x,0))).map (algebraMap ℚ ℝ) := by
  have he := blockLift_arch_component U (fun i j => algebraMap K (AdeleRing (𝓞 K) K) (x i j))
  have hh : ((fun i j => algebraMap K (AdeleRing (𝓞 K) K) (x i j)),(0:Fin d → RatAdele)) =
      splitDiag (x,(0:Fin d → ℚ)) := by
    refine Prod.ext rfl ?_
    funext i
    exact (map_zero ratDiag).symm
  rw [hh,blockLift_diag] at he
  exact he.symm

theorem archFirst_action (e : Fin n ≃ Fin a × FiniteIndex K)
    (U : RationalBlockSplit K a a d n n)
    (hu : ∀ X : Rect a a K, U (X,0) =
      restrictEntries (rationalCoords e) (rationalCoords e) X)
    (X : ArchAdelicGL K a) :
    archFirst U X.val = (archAction (rationalCoords e) X).val := by
  let u := rationalCoords e
  have h (Y : Rect a a (InfiniteAdeleRing K)) (z : Fin n → ℚ) :
      archFirst U Y *ᵥ (fun i => (z i : ℝ)) =
        archCoordinates u ((Matrix.of Y) *ᵥ
          (fun i => algebraMap K (InfiniteAdeleRing K) (u z i))) := by
    refine (DenseRange.piMap (fun _ : Fin a => DenseRange.piMap
      (fun _ : Fin a => archField_dense K))).induction_on
      (p:=fun Y => archFirst U Y *ᵥ (fun i => (z i : ℝ)) =
        archCoordinates u ((Matrix.of Y) *ᵥ
          (fun i => algebraMap K (InfiniteAdeleRing K) (u z i)))) Y
      (isClosed_eq ((archFirst_continuous U).matrix_mulVec continuous_const)
        ((archCoordinates_continuous u).comp (continuous_id.matrix_mulVec continuous_const))) ?_
    intro x
    change archFirst U (fun i j => algebraMap K (InfiniteAdeleRing K) (x i j)) *ᵥ _ = _
    rw [archFirst_principal,hu]
    let M := restrictEntries u u (Matrix.of x)
    have h1 := (funext ((algebraMap ℚ ℝ).map_mulVec M z)).symm
    have h2 := funext ((algebraMap K (InfiniteAdeleRing K)).map_mulVec (Matrix.of x) (u z))
    have h3 := archCoordinates_diag u (M *ᵥ z)
    unfold M at h3
    rw [restrictEntries_mulVec] at h3
    exact h1.trans (h3.symm.trans (congrArg (archCoordinates u) h2))
  apply Matrix.mulVec_injective
  funext y
  refine (DenseRange.piMap (fun _ : Fin n => Rat.denseRange_cast)).induction_on
    (p:=fun y => archFirst U X.val *ᵥ y = (archAction u X).val *ᵥ y) y
    (isClosed_eq (continuous_const.matrix_mulVec continuous_id)
      (continuous_const.matrix_mulVec continuous_id)) ?_
  intro z
  exact (h X.val z).trans ((archCoordinates_mulVec u X _).trans
    (congrArg _ (archCoordinates_diag u z)))

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem blockLift_comp_smul (U : RationalBlockSplit K a b d n m) (t : RatAdele)
    (z : Fin d → RatAdele) :
    blockLift U (0,t • z) = t • blockLift U (0,z) := by
  have he (y : Fin d → RatAdele) :
      (fullSplitCoords K a b d).symm (0,y) = Sum.elim (fun _ => 0) y := by
    funext j
    cases j with
    | inl i => exact congrFun (map_zero (fullRectCoords K a b).symm) i
    | inr i => rfl
  have hs : (Sum.elim (fun _ : Fin (a*b*finrank ℚ K) => (0:RatAdele)) (t • z)) =
      t • Sum.elim (fun _ => 0) z := by
    funext j; cases j <;> simp
  simp only [blockLift,AddEquiv.trans_apply,he,hs]
  have hr (x : splitIndex K a b d → RatAdele) :
      ratExtension (blockChange U) (t • x) = t • ratExtension (blockChange U) x :=
    Matrix.mulVec_smul ((LinearMap.toMatrix' (blockChange U).toLinearMap).map ratDiag) t x
  rw [hr]
  rfl

theorem blockLift_comp_sum (U : RationalBlockSplit K a b d n m) (z : Fin d → RatAdele) :
    blockLift U (0,z) =
      ∑ i : Fin d, z i • rectDiag (U (0,Pi.single i 1)) := by
  have he : (((0 : Rect a b (AdeleRing (𝓞 K) K)),z)) =
      ∑ i : Fin d, ((0 : Rect a b (AdeleRing (𝓞 K) K)),z i • (ratDiag ∘ Pi.single i 1)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    rw [Prod.snd_sum]
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [blockLift_comp_smul,←blockLift_diag]
  have hz : splitDiag ((0:Rect a b K), Pi.single i (1:ℚ)) =
      (0,ratDiag ∘ Pi.single i 1) := by
    apply Prod.ext _ rfl
    funext k l
    exact map_zero _
  rw [hz]

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

theorem blockLift_comp_range (U : RationalBlockSplit K a b d n m) 
    {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin m) (Fin m) ℚ}
    (hu : ∀ z, Matrix.of (U (0,z)) ∈ LinearMap.range (sylvester B C))
    (z : Fin d → RatAdele) :
    ∃ W : Matrix (Fin n) (Fin m) RatAdele,
      W * C.map ratDiag - B.map ratDiag * W = Matrix.of (blockLift U (0,z)) := by
  choose L hL using fun i : Fin d => hu (Pi.single i 1)
  have he (i : Fin d) : (L i).map ratDiag * C.map ratDiag - B.map ratDiag * (L i).map ratDiag =
      Matrix.of (rectDiag (U (0,Pi.single i 1))) := by
    have hh : L i * C - B * L i = Matrix.of (U (0,Pi.single i 1)) := hL i
    rw [←Matrix.map_mul,←Matrix.map_mul]
    exact (Matrix.map_sub ratDiag (map_sub ratDiag) _ _).symm.trans (congrArg (fun M => M.map ratDiag) hh)
  refine ⟨∑ i, z i • (L i).map ratDiag,?_⟩
  rw [Matrix.sum_mul,Matrix.mul_sum,←Finset.sum_sub_distrib,blockLift_comp_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,←smul_sub,he]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply]

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open Matrix Polynomial
variable {K ι κ : Type*} [CommRing K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- A rectangular intertwiner also intertwines polynomial evaluations. -/
theorem ring_intertwine_aeval {B : Matrix ι ι K} {C : Matrix κ κ K} {X : Matrix ι κ K}
    (h : X * C = B * X) (p : K[X]) :
    X * aeval C p = aeval B p * X := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c =>
    have hn : X * C ^ n = B ^ n * X := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_succ]
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, hn]

variable {B : Matrix ι ι K} {C : Matrix κ κ K} {Z : Matrix ι κ K}
/-- The divided difference on an intertwining block is the ordinary derivative. -/
theorem ring_aeval_intertwiner (hz : Z * C = B * Z) (p : K[X]) :
    aeval (fromBlocks B Z 0 C) p =
      fromBlocks (aeval B p) (aeval B (derivative p) * Z) 0 (aeval C p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one]
    simpa using (fromBlocks_smul a (1 : Matrix ι ι K) 0 0 (1 : Matrix κ κ K))
  | add p q hp hq =>
    simp only [map_add,hp,hq,fromBlocks_add,add_zero,Matrix.add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,ih,aeval_X,fromBlocks_multiply,
      derivative_mul (g := X),derivative_X,mul_one]
    simp only [map_add,map_mul,aeval_X]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.add_mul,
      Matrix.mul_assoc,hz]
    rw [add_comm]

theorem projected_divided_difference (Y Z W : Matrix ι κ K)
    (hz : Z * C = B * Z) (hw : W * C - B * W = Y-Z)
    (f : K[X]) (hB : aeval B f = 0) (hC : aeval C f = 0) :
    aeval (fromBlocks B Y 0 C) f =
      fromBlocks 0 (aeval B (derivative f) * Z) 0 0 := by
  let U := fromBlocks (1 : Matrix ι ι K) W 0 (1 : Matrix κ κ K)
  have he : U * fromBlocks B Z 0 C = fromBlocks B Y 0 C * U := by
    simp [U, fromBlocks_multiply]
    rw [show W*C = Y-Z+B*W by rw [← hw];abel]
    abel
  have hi : U * fromBlocks 1 (-W) 0 1 = 1 := by simp [U, fromBlocks_multiply]
  have hp := ring_intertwine_aeval he f
  rw [ring_aeval_intertwiner hz,hB,hC] at hp
  rw [← Matrix.mul_one (aeval _ _), ← hi, ← Matrix.mul_assoc, ← hp]
  simp [U, fromBlocks_multiply]

end Matrices.Prescribed
