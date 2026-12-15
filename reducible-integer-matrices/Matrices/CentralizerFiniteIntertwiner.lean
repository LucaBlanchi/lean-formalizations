module

public import Matrices.CentralizerBlockDensity
public import Matrices.PrescribedLayerGroup

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b d n m : ℕ}

def maskRat (x : RatAdele) : RatAdele := (0,x.2)

def maskSplit (w : Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) :
    Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele) :=
  (fun i j => (0,(w.1 i j).2),maskRat ∘ w.2)

theorem fullSplitCoords_mask (x : splitIndex K a b d → RatAdele) :
    fullSplitCoords K a b d (maskRat ∘ x) = maskSplit (fullSplitCoords K a b d x) := by
  apply Prod.ext
  · funext i j
    apply Prod.ext
    · exact congrFun (map_zero (archCoordinates (rationalCoords
        (finProdFinEquiv.symm : Fin (a*b*finrank ℚ K) ≃ Fin (a*b) × FiniteIndex K))).symm)
          (finProdFinEquiv (i,j))
    rfl
  rfl

theorem ratExtension_mask {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (x : I → RatAdele) :
    ratExtension e (maskRat ∘ x) = maskRat ∘ ratExtension e x := by
  have he (y : I → RatAdele) : maskRat ∘ y = ((0,1):RatAdele) • y := by
    funext i
    apply Prod.ext <;> simp [maskRat,smul_eq_mul]
  rw [he]
  change ((LinearMap.toMatrix' e.toLinearMap).map ratDiag) *ᵥ _ = _
  rw [Matrix.mulVec_smul]
  funext j
  apply Prod.ext <;> simp [maskRat,smul_eq_mul,ratExtension]

theorem blockLift_mask (u : RationalBlockSplit K a b d n m)
    (w : Rect a b (AdeleRing (𝓞 K) K) × (Fin d → RatAdele)) :
    blockLift u (maskSplit w) = fun i j => maskRat (blockLift u w i j) := by
  obtain ⟨x,rfl⟩ := (fullSplitCoords K a b d).surjective w
  rw [←fullSplitCoords_mask,blockLift]
  simp only [AddEquiv.trans_apply,AddEquiv.symm_apply_apply,ratExtension_mask]
  rfl

theorem blockLift_finite_diag (u : RationalBlockSplit K a b d n m)
    (X : Rect a b K) (z : Fin d → ℚ) :
    blockLift u (fun i j => (0,algebraMap K (FinRing K) (X i j)),
      fun i => (0,algebraMap ℚ (FinRing ℚ) (z i))) =
      fun i j => (0,algebraMap ℚ (FinRing ℚ) (u (X,z) i j)) := by
  have h := blockLift_mask u (splitDiag (X,z))
  rw [blockLift_diag] at h
  exact h

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a n d : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

theorem finiteMatrix_principal (g : Matrix (Fin a) (Fin a) K) :
    (finiteCoords e).matrix (g.map (algebraMap K (FinRing K))) =
      (restrictEntries (rationalCoords e) (rationalCoords e) g).map
        (algebraMap ℚ (FinRing ℚ)) := by
  let M := restrictEntries (rationalCoords e) (rationalCoords e) g
  let φ := algebraMap ℚ (FinRing ℚ)
  let ψ := algebraMap K (FinRing K)
  have he (x : Fin n → ℚ) :
      (finiteCoords e).matrix (g.map ψ) *ᵥ (fun i => φ (x i)) =
        fun i => φ ((M *ᵥ x) i) := by
    apply (finiteCoords e).u.injective
    rw [FinCoords.matrix_apply,finiteCoords_diagonal,finiteCoords_diagonal]
    unfold M
    rw [restrictEntries_mulVec]
    exact funext fun i => (ψ.map_mulVec g (rationalCoords e x) i).symm
  ext i j : 1
  have hh := congrFun (he (Pi.single j 1)) i
  have hx : (fun k : Fin n => φ ((Pi.single j (1 : ℚ) : Fin n → ℚ) k)) =
      Pi.single j (1 : FinRing ℚ) := by
    funext k
    by_cases h : k = j <;> simp [h]
  rw [hx,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
  exact hh

theorem finiteMatrix_integral_iff (g : Matrix (Fin a) (Fin a) (FinRing K)) :
    (finiteCoords e).matrix g ∈ (integralMatrixMap ℚ n).range ↔
      g ∈ (integralMatrixMap K a).range := by
  rw [integralMatrix_iff,integralMatrix_iff]
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := (finiteCoords e).u.surjective x
    rw [← FinCoords.matrix_apply,(finiteCoords e).integers]
    exact h _ (((finiteCoords e).integers y).mp hx)
  intro h y hy
  rw [← (finiteCoords e).integers,FinCoords.matrix_apply]
  exact h _ (((finiteCoords e).integers y).mpr hy)

theorem blockLift_finite_intertwiner (U : RationalBlockSplit K a a d n n)
    (hu : ∀ X : Rect a a K, U (X,0) =
      restrictEntries (rationalCoords e) (rationalCoords e) X)
    (X : Rect a a (FinRing K)) :
    blockLift U (fun i j => (0,X i j),0) =
      fun i j => (0,(finiteCoords e).matrix X i j) := by
  have hh : Continuous (fun X : Rect a a (FinRing K) =>
      blockLift U (fun i j => (0,X i j),0)) :=
    (blockLift_continuous U).comp
      ((continuous_pi fun i => continuous_pi fun j =>
        continuous_const.prodMk ((continuous_apply j).comp (continuous_apply i))).prodMk continuous_const)
  have hr : Continuous (fun X : Rect a a (FinRing K) =>
      (fun i j => (0,(finiteCoords e).matrix X i j) : Rect n n RatAdele)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_const.prodMk
      ((continuous_apply j).comp ((continuous_apply i).comp (finiteCoords e).continuous_matrix_map))
  refine (DenseRange.piMap (fun _ : Fin a => DenseRange.piMap
    (fun _ : Fin a => finiteLevel_dense K))).induction_on
    (p:=fun X => blockLift U (fun i j => (0,X i j),0) =
      fun i j => (0,(finiteCoords e).matrix X i j)) X (isClosed_eq hh hr) ?_
  intro x
  have he := blockLift_finite_diag U x 0
  have hz : (fun i : Fin d => ((0:ℝ),algebraMap ℚ (FinRing ℚ) ((0 : Fin d → ℚ) i))) = 0 := by
    funext i; simp
  rw [hz,hu] at he
  change blockLift U _ = fun i j => (0,(finiteCoords e).matrix
    ((Matrix.of x).map (algebraMap K (FinRing K))) i j)
  simp only [finiteMatrix_principal]
  exact he

end
end Matrices.Prescribed
