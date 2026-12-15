module

public import Matrices.SectionVolume

@[expose] public section

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section

variable {n : ℕ}

theorem sectionSpan_mul_le (l : Fin n → Fin 2) (P : Matrix (Fin n) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hr : R.BlockTriangular l) :
    sectionSpan l (P*R) ≤ sectionSpan l P := by
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change l j = 0 at hj
  have he : WithLp.toLp 2 ((P*R).col j) =
      ∑ i, R i j • (WithLp.toLp 2 (P.col i) : EuclideanSpace ℝ (Fin n)) := by
    ext k
    simp [Matrix.mul_apply,mul_comm]
  change WithLp.toLp 2 ((P*R).col j) ∈ sectionSpan l P
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases h : l i = 0
  · exact smul_mem _ _ (subset_span ⟨i,h,rfl⟩)
  · rw [hr (show l j < l i by omega),zero_smul]
    exact zero_mem _

theorem sectionSpan_integral (l : Fin n → Fin 2) (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (W : RatSpace n)
    (hw : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | l j = 0}) = W)
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : (integralGLMap _ γ).val = Q * qrUpper (integralGLMap _ γ).val) :
    sectionSpan l Q = euclideanSpan W := by
  let G := (integralGLMap _ γ).val
  let R := qrUpper G
  have hr : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hr
  have he : sectionSpan l G = euclideanSpan W := by
    rw [← integralColumns_prefix γ _ _ hw]
    simp only [sectionSpan,G,show ⇑(integralColumns γ) = _ from funext (integralColumns_apply γ)]
  rw [← he]
  change G = Q * R at h
  apply le_antisymm
  · have hh : Q = G*R⁻¹ := by rw [h,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
    rw [hh]
    exact sectionSpan_mul_le l G (fun {_ _} h => hs (hl.reflect_lt h))
  · rw [h]
    exact sectionSpan_mul_le l Q (fun {_ _} h => hr (hl.reflect_lt h))

theorem sectionMatrix_integral (l : Fin n → Fin 2) (hl : Monotone l) (γ : GL (Fin n) ℤ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Qᵀ * Q = 1)
    (h : (integralGLMap _ γ).val = Q * qrUpper (integralGLMap _ γ).val)
    (e : SectionSpace l ≃L[ℝ] SectionSpace l)
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin) (z : FlagEntry l → ℤ) :
    sectionMatrix l Q (e (intPoint z)) = (flagIntMatrix l γ z).map (Int.castRingHom ℝ) := by
  let G := (integralGLMap _ γ).val
  let R := qrUpper G
  have hr : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hr
  have hγ := congrArg (fun u : GL (Fin n) ℝ => u.val) ((integralGLMap n).map_inv γ)
  change ((γ⁻¹).val.map (Int.castRingHom ℝ)) = ((integralGLMap n γ)⁻¹).val at hγ
  have hh : (entryMat l z).map (Int.castRingHom ℝ) = entryMat l (fun a => (z a : ℝ)) := by
    ext i j
    by_cases h : l i ≤ l j <;> simp [entryMat,h]
  rw [flagIntMatrix,Matrix.map_mul,Matrix.map_mul,hγ,hh,
    ← Matrix.inv_eq_left_inv (Units.inv_mul (integralGLMap n γ))]
  change sectionMatrix l Q (e.toLinearMap (intPoint z)) = G * _ * G⁻¹
  rw [he]
  change Q * entryMat l (flagEntryTransport l R R⁻¹ *ᵥ fun a => (z a:ℝ)) * Qᵀ = _
  rw [entryMat_transport l hl hr hs]
  change G = Q * R at h
  have hi : G⁻¹ = R⁻¹ * Qᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [h,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,hq,Matrix.one_mul,Matrix.nonsing_inv_mul _ hu]
  rw [hi,h]
  simp only [Matrix.mul_assoc]

end
end Matrices

namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
open scoped Pointwise
noncomputable section

variable {n : ℕ}

theorem orthogonalSection_convex (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (b : Body) :
    Convex ℝ (orthogonalSection l Q b 1) := by
  cases b with
  | ball => rw [orthogonalSection_ball l hq]; exact convex_closedBall _ _
  | box =>
    intro x hx y hy a b ha hb hab i j
    rw [map_add,map_smul,map_smul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have h₁ := mul_le_mul_of_nonneg_left (hx i j) ha
    have h₂ := mul_le_mul_of_nonneg_left (hy i j) hb
    linarith

theorem orthogonalSection_smul (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (b : Body) {T : ℝ} (ht : 0 < T) :
    T • orthogonalSection l Q b 1 = orthogonalSection l Q b T := by
  cases b with
  | ball =>
    rw [orthogonalSection_ball l hq,orthogonalSection_ball l hq,
      _root_.smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_pos ht,mul_one]
  | box =>
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩ i j
      rw [map_smul,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le (hy i j)
    · intro hz
      refine ⟨T⁻¹ • z,?_,smul_inv_smul₀ ht.ne' z⟩
      intro i j
      rw [map_smul,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht),
        inv_mul_le_iff₀ ht,mul_one]
      exact hz i j

theorem cosetRegion_section (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (b : Body)
    (L : Submodule ℤ (SectionSpace l)) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : SectionSpace l) {q T : ℝ} (h : 0 < q) (ht : 0 < T) (hr : q * latticeCellRadius L ≤ T) :
    let d := Fintype.card (FlagEntry l)
    (T-q*latticeCellRadius L)^d * sectionVolume l b (sectionSpan l Q) ≤
      (cosetRegion L x q (orthogonalSection l Q b T)).ncard * (q^d * ZLattice.covolume L) ∧
    (cosetRegion L x q (orthogonalSection l Q b T)).ncard * (q^d * ZLattice.covolume L) ≤
      (T+q*latticeCellRadius L)^d * sectionVolume l b (sectionSpan l Q) := by
  have hh := cosetRegion_convex L x volume
    (isBounded_closedBall.subset (orthogonalSection_subset_ball l hq b zero_le_one))
    (orthogonalSection_convex l hq b) (ball_subset_orthogonalSection l hq b 1) h hr
  rw [orthogonalSection_smul l hq b ht,finrank_euclideanSpace] at hh
  rw [sectionVolume_eq _ _ hq]
  exact hh

end
end Matrices
