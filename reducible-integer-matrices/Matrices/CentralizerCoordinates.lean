module

public import Matrices.AdelicAdditiveAction
public import Matrices.CentralizerRationalHaar

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal Classical
noncomputable section

def coordPair {A B C D I J : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (u : (I → A) ≃+ (J → B))
    (v : (I → C) ≃+ (J → D)) : (I → A × C) ≃+ (J → B × D) where
  toFun x j := (u (fun i => (x i).1) j, v (fun i => (x i).2) j)
  invFun x i := (u.symm (fun j => (x j).1) i, v.symm (fun j => (x j).2) i)
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp
  map_add' x y := by
    funext j
    apply Prod.ext
    · exact congrFun (map_add u (fun i => (x i).1) (fun i => (y i).1)) j
    · exact congrFun (map_add v (fun i => (x i).2) (fun i => (y i).2)) j

theorem coordPair_continuous {A B C D I J : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {u : (I → A) ≃+ (J → B)}
    {v : (I → C) ≃+ (J → D)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (coordPair u v) :=
  continuous_pi fun j => ((continuous_apply j).comp
    (hu.comp (continuous_pi fun i => (continuous_apply i).fst))).prodMk
    ((continuous_apply j).comp (hv.comp (continuous_pi fun i => (continuous_apply i).snd)))

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

def fullCoords : (Fin n → RatAdele) ≃+ AdelicVector K a :=
  coordPair (archCoordinates (rationalCoords e)).symm (finiteCoords e).u

theorem fullCoords_continuous : Continuous (fullCoords e) :=
  coordPair_continuous (archCoordinates_symm_continuous _) (finiteCoords e).cont

theorem fullCoords_symm_continuous : Continuous (fullCoords e).symm :=
  coordPair_continuous (archCoordinates_continuous (rationalCoords e)) (finiteCoords e).symm

theorem fullCoords_diagonal (x : Fin n → ℚ) :
    fullCoords e (fun i => ratDiag (x i)) = adelicDiagonalVector (rationalCoords e x) := by
  funext j
  apply Prod.ext
  · have h : (archCoordinates (rationalCoords e)).symm (fun i => (x i:ℝ)) =
        fun i => algebraMap K (InfiniteAdeleRing K) (rationalCoords e x i) := by
      apply (archCoordinates (rationalCoords e)).injective
      rw [AddEquiv.apply_symm_apply]
      apply (extendedCoordinates (rationalCoords e)).injective
      have hh := extendedCoordinates_rat (rationalCoords e) x
      simp only [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] at hh
      exact hh.trans ((extendedCoordinates (rationalCoords e)).apply_symm_apply _).symm
    exact congrFun h j
  exact congrFun (finiteCoords_diagonal e x) j

abbrev ratVectorLattice (I : Type) :=
  additiveCopies I ratDiag.toAddMonoidHom.range

theorem ratVectorLattice_mem {I : Type} (x : I → RatAdele) :
    x ∈ ratVectorLattice I ↔ ∃ z : I → ℚ, ratDiag ∘ z = x := by
  constructor
  · intro hx
    choose z hz using hx
    exact ⟨z,funext hz⟩
  rintro ⟨z,rfl⟩ i
  exact ⟨z i,rfl⟩

instance ratVectorLattice_countable {I : Type} [Finite I] :
    Countable (ratVectorLattice I) := by
  let f (z : I → ℚ) : ratVectorLattice I := ⟨_,(ratVectorLattice_mem _).mpr ⟨z,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := (ratVectorLattice_mem _).mp x.property
    exact ⟨z,Subtype.ext hz⟩
  exact hf.countable

theorem fullCoords_preserving :
    MeasurePreserving (fullCoords e) (Measure.pi fun _ => ratAdeleHaar) (adelicVectorHaar K a) := by
  have : Countable (additiveCopies (Fin a) (AdeleRing.principalSubgroup (𝓞 K) K)) :=
    adelicVectorLattice_countable
  refine (centralizerUnitCell_rat.pi (Fin n)).preserving ((centralizerUnitCell_adele K).pi (Fin a))
    (fullCoords e) (fullCoords_continuous e) (fullCoords_symm_continuous e) ?_
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := (ratVectorLattice_mem _).mp hy
    exact (adelicVectorLattice_mem _).mpr ⟨rationalCoords e z,(fullCoords_diagonal e z).symm⟩
  intro hx
  obtain ⟨v,rfl⟩ := (adelicVectorLattice_mem _).mp hx
  obtain ⟨z,rfl⟩ := (rationalCoords e).surjective v
  exact ⟨_,(ratVectorLattice_mem _).mpr ⟨z,rfl⟩,fullCoords_diagonal e z⟩

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ratExtension (u : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) :
    (I → RatAdele) ≃+ (J → RatAdele) where
  toFun := ((LinearMap.toMatrix' u.toLinearMap).map ratDiag).mulVec
  invFun := ((LinearMap.toMatrix' u.symm.toLinearMap).map ratDiag).mulVec
  map_add' := mulVec_add _
  left_inv x := by
    rw [mulVec_mulVec,← Matrix.map_mul,← LinearMap.toMatrix'_comp]
    rw [show u.symm.toLinearMap.comp u.toLinearMap = LinearMap.id from
      LinearMap.ext (fun y => u.symm_apply_apply y)]
    rw [LinearMap.toMatrix'_id,Matrix.map_one _ (map_zero ratDiag) (map_one ratDiag),one_mulVec]
  right_inv x := by
    rw [mulVec_mulVec,← Matrix.map_mul,← LinearMap.toMatrix'_comp]
    rw [show u.toLinearMap.comp u.symm.toLinearMap = LinearMap.id from
      LinearMap.ext (fun y => u.apply_symm_apply y)]
    rw [LinearMap.toMatrix'_id,Matrix.map_one _ (map_zero ratDiag) (map_one ratDiag),one_mulVec]

theorem ratExtension_continuous (u : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) :
    Continuous (ratExtension u) :=
  continuous_const.matrix_mulVec continuous_id

theorem ratExtension_diag (u : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (x : I → ℚ) :
    ratExtension u (ratDiag ∘ x) = ratDiag ∘ u x := by
  have H := funext (ratDiag.map_mulVec (LinearMap.toMatrix' u.toLinearMap) x)
  rw [LinearMap.toMatrix'_mulVec] at H
  exact H.symm

theorem ratExtension_preserving (u : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) :
    MeasurePreserving (ratExtension u) (Measure.pi fun _ => ratAdeleHaar)
      (Measure.pi fun _ => ratAdeleHaar) := by
  have hLC := finite_adeles_locallyCompact ℚ
  refine (centralizerUnitCell_rat.pi I).preserving (centralizerUnitCell_rat.pi J)
    (ratExtension u) (ratExtension_continuous u) (ratExtension_continuous u.symm) ?_
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,rfl⟩ := (ratVectorLattice_mem _).mp hz
    exact (ratVectorLattice_mem _).mpr ⟨_,(ratExtension_diag u a).symm⟩
  intro hx
  obtain ⟨v,rfl⟩ := (ratVectorLattice_mem _).mp hx
  obtain ⟨z,rfl⟩ := u.surjective v
  exact ⟨_,(ratVectorLattice_mem _).mpr ⟨z,rfl⟩,ratExtension_diag u z⟩

end
end Matrices.Prescribed
