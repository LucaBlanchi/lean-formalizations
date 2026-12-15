module

public import Matrices.ComplementProjection
public import Matrices.RationalHeightLower
public import Matrices.RationalHeightBound
public import Matrices.SectionInvariant

@[expose] public section


namespace Matrices
open Matrix Module Submodule
variable {n : ℕ} {W U : Submodule ℚ (Fin n → ℚ)}

theorem complementary_integer_sum (hc : IsCompl W U) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ rationalHeight W * rationalHeight U ∧
      ∀ z : Fin n → ℤ, ∃ y : Fin n → ℤ, y ∈ rationalSection U ∧ d • z - y ∈ rationalSection W := by
  obtain ⟨d,hp,hd,h⟩ := complementary_denominator hc
  refine ⟨d,hp,hd,fun z => ?_⟩
  have he (v : Fin n → ℤ) (V : Submodule ℚ (Fin n → ℚ)) :
      euclideanIntVector v ∈ euclideanSpan V ↔ v ∈ rationalSection V := by
    change euclideanCoordinates n ((euclideanCoordinates n).symm (castRealVec n v)) ∈
      realSpan V ↔ castRatVec _ v ∈ V
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact rationalToReal_mem_realSpan V
  have hz : euclideanIntVector z ∈ euclideanIntegerLattice n := by
    change euclideanCoordinates n (euclideanIntVector z) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨z,rfl⟩
  obtain ⟨y,hy,hw⟩ := h _ hz
  obtain ⟨u,hu⟩ := euclideanSection_integral U hy
  have heq : y.val = euclideanIntVector u := by
    ext i
    exact (hu i).trans (castRealVec_apply u i).symm
  refine ⟨u,(he u U).mp (heq ▸ y.property),(he _ W).mp ?_⟩
  rw [heq] at hw
  simpa only [euclideanIntVector,map_sub,map_nsmul] using hw

theorem complementary_integer_matrix (hc : IsCompl W U) (A G : Matrix (Fin n) (Fin n) ℤ)
    (hW : ∀ x ∈ W, A.map (Int.castRingHom ℚ) *ᵥ x ∈ W)
    (hU : ∀ x ∈ U, A.map (Int.castRingHom ℚ) *ᵥ x ∈ U)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : G * M = A * G) :
    ∃ (d : ℕ) (Y : Matrix (Fin n) (Fin n) ℤ), 0 < d ∧
      (d:ℝ) ≤ rationalHeight W * rationalHeight U ∧ A * Y = Y * M ∧
      (∀ j, Y.col j ∈ rationalSection U) ∧ (∀ j, d • G.col j - Y.col j ∈ rationalSection W) := by
  obtain ⟨d,hp,hd,h⟩ := complementary_integer_sum hc
  choose y hy hz using fun j => h (G.col j)
  let Y : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => y j i
  have aux (V : Submodule ℚ (Fin n → ℚ)) (hV : ∀ x ∈ V, A.map (Int.castRingHom ℚ) *ᵥ x ∈ V)
      (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : ∀ j, Z.col j ∈ rationalSection V) (j : Fin n) :
      (A*Z - Z*M).col j ∈ rationalSection V := by
    have hh : (Z*M).col j = ∑ i, M i j • Z.col i := by
      ext k
      simp [Matrix.col, Matrix.mul_apply, Finset.sum_apply, mul_comm]
    change (A*Z).col j - (Z*M).col j ∈ rationalSection V
    rw [hh]
    exact (rationalSection V).sub_mem (rationalSection_invariant V A hV _ (hZ j))
      ((rationalSection V).sum_mem fun i _ => (rationalSection V).smul_mem _ (hZ i))
  refine ⟨d,Y,hp,hd,?_,hy,hz⟩
  apply sub_eq_zero.mp
  ext i j
  have hu := aux U hU Y hy j
  have hw := aux W hW (d • G - Y) hz j
  rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc,hM,
    show d • (A*G) - A*Y - (d • (A*G) - Y*M) = -(A*Y - Y*M) by abel] at hw
  have hw' : (A*Y - Y*M).col j ∈ rationalSection W :=
    (rationalSection W).neg_mem_iff.mp hw
  have he := Submodule.disjoint_def.mp hc.disjoint _ ((mem_rationalSection _).mp hw') ((mem_rationalSection _).mp hu)
  exact congrFun (castRatVec_injective (he.trans (map_zero _).symm)) i

end Matrices
