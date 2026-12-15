module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Analysis.Complex.Polynomial.Basic

public import Matrices.Sylvester
public import Matrices.FrobVolume
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

namespace Matrices.Prescribed

open Matrix Polynomial Finset
open scoped Kronecker

variable {K L ι κ : Type*} [Field K] [Field L] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

theorem sylvester_det (B : Matrix ι ι K) (C : Matrix κ κ K) :
    LinearMap.det (Matrices.sylvester B C) = (Cᵀ ⊗ₖ 1 - 1 ⊗ₖ B :
      Matrix (κ × ι) (κ × ι) K).det := by
  let e : Matrix ι κ K ≃ₗ[K] (κ × ι → K) :=
    { toFun := Matrix.vec, invFun := fun v => Matrix.of fun i j => v (j,i)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : e.toLinearMap ∘ₗ Matrices.sylvester B C ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (Cᵀ ⊗ₖ 1 - 1 ⊗ₖ B) := by
    apply LinearMap.ext
    intro v
    obtain ⟨X,rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    change Matrix.vec (X*C-B*X) = (Cᵀ ⊗ₖ 1 - 1 ⊗ₖ B) *ᵥ Matrix.vec X
    rw [Matrix.sub_mulVec,Matrix.kronecker_mulVec_vec,Matrix.kronecker_mulVec_vec,
      Matrix.transpose_transpose,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
    rfl
  rw [← LinearMap.det_conj (Matrices.sylvester B C) e,he,LinearMap.det_toLin']

theorem sylvester_det_map (φ : K →+* L) (B : Matrix ι ι K) (C : Matrix κ κ K) :
    φ (LinearMap.det (Matrices.sylvester B C)) =
      LinearMap.det (Matrices.sylvester (B.map φ) (C.map φ)) := by
  rw [sylvester_det,sylvester_det,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply,apply_ite φ]

theorem sylvester_det_diagonal (x : ι → K) (y : κ → K) :
    LinearMap.det (Matrices.sylvester (diagonal x) (diagonal y)) =
      (diagonal y).charpoly.resultant (diagonal x).charpoly := by
  rw [sylvester_det,diagonal_transpose]
  have he : (diagonal y ⊗ₖ 1 - 1 ⊗ₖ diagonal x : Matrix (κ × ι) (κ × ι) K) =
      diagonal (fun z => y z.1 - x z.2) := by
    rw [← diagonal_one,← diagonal_one,diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal,← diagonal_sub]
    simp
  rw [he,det_diagonal,Fintype.prod_prod_type,Matrix.charpoly_diagonal,
    Matrix.charpoly_diagonal,resultant_prod_left _ _ _ _ (by simp) le_rfl]
  refine prod_congr rfl fun j _ => ?_
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl,eval_prod]
  simp

theorem sylvester_det_similar {B B' : Matrix ι ι K} {C C' : Matrix κ κ K}
    (P : GL ι K) (Q : GL κ K) (hp : P.val * B' = B * P.val)
    (hq : Q.val * C' = C * Q.val) :
    LinearMap.det (Matrices.sylvester B C) = LinearMap.det (Matrices.sylvester B' C') := by
  let e : Matrix ι κ K ≃ₗ[K] Matrix ι κ K :=
    { toFun := fun X => P.val * X * (Q⁻¹).val
      invFun := fun X => (P⁻¹).val * X * Q.val
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
        simp [Matrix.mul_assoc]
      right_inv := fun X => by
        simp only [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
        simp [Matrix.mul_assoc]
      map_add' := fun X Y => by rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  have he : e.toLinearMap ∘ₗ Matrices.sylvester B' C' ∘ₗ e.symm.toLinearMap =
      Matrices.sylvester B C := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    change P.val * ((P⁻¹).val * X * Q.val * C' - B' * ((P⁻¹).val * X * Q.val)) * (Q⁻¹).val =
      X*C-B*X
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc P.val B',hp,
      Matrix.mul_assoc _ Q.val C',hq]
    simp only [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
    simp [Matrix.mul_assoc]
  rw [← LinearMap.det_conj (Matrices.sylvester B' C') e,he]

end Matrices.Prescribed
namespace Matrices.Prescribed

open Module Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_eigenbasis {K : Type*} [Field K] [IsAlgClosed K] (A : Matrix ι ι K)
    (h : Module.End.IsSemisimple A.toLin') :
    ∃ (d : ι → K) (P : GL ι K),P.val * diagonal d = A * P.val := by
  classical
  let S := {v : ι → K | ∃ z : K, A *ᵥ v = z • v}
  have hs : Submodule.span K S = ⊤ := by
    refine top_unique ?_
    rw [← h.iSup_eigenspace_eq_top]
    exact iSup_le fun μ x hx => Submodule.subset_span
      ⟨μ,Module.End.mem_eigenspace_iff.mp hx⟩
  obtain ⟨s,hsub,hsp,hi⟩ := exists_linearIndependent K S
  let b := Basis.mk hi (by simpa using (hsp.trans hs).ge)
  let : Fintype s := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let e : s ≃ ι := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_pi K))
  let c := b.reindex e
  have hh (i : ι) : c i ∈ S := by
    rw [show c i = b (e.symm i) from Basis.reindex_apply _ _ _]
    simpa [b] using hsub (e.symm i).property
  choose d hd using (show ∀ i, ∃ z, A *ᵥ c i = z • c i from hh)
  let v := Pi.basisFun K ι
  let U : GL ι K := {
    val := v.toMatrix c
    inv := c.toMatrix v
    val_inv := by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]
    inv_val := by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self] }
  refine ⟨d,U,?_⟩
  ext i j
  have hu (k l) : U.val k l = c l k := by simp [U,v,Basis.toMatrix_apply]
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [hu]
  simpa [Matrix.mulVec,dotProduct,mul_comm] using (congrFun (hd j) i).symm

end Matrices.Prescribed


namespace Matrices.Prescribed

open Matrix Polynomial Module

variable {ι κ K : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

private theorem conjugate_charpoly {A A' : Matrix ι ι K}
    (P : GL ι K) (hp : P.val * A' = A * P.val) : A'.charpoly = A.charpoly := by
  have he : A' = (P⁻¹).val * A * P.val := by
    rw [Matrix.mul_assoc,← hp,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  rw [he,charpoly_mul_comm,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]

theorem sylvester_resultant_closed [IsAlgClosed K] (B : Matrix ι ι K) (C : Matrix κ κ K)
    (hb : Module.End.IsSemisimple B.toLin') (hc : Module.End.IsSemisimple C.toLin') :
    LinearMap.det (Matrices.sylvester B C) = C.charpoly.resultant B.charpoly := by
  obtain ⟨x,P,hP⟩ := matrix_eigenbasis B hb
  obtain ⟨y,Q,hQ⟩ := matrix_eigenbasis C hc
  rw [sylvester_det_similar P Q hP hQ,sylvester_det_diagonal,
    conjugate_charpoly P hP,conjugate_charpoly Q hQ]

theorem complex_semisimple {A : Matrix ι ι ℝ} {p : ℝ[X]} (hp : p.Separable)
    (ha : aeval A p = 0) : Module.End.IsSemisimple (A.map (algebraMap ℝ ℂ)).toLin' := by
  let φ := algebraMap ℝ ℂ
  let ψ : Matrix ι ι ℝ →+* Module.End ℂ (ι → ℂ) :=
    Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp φ.mapMatrix
  have he : (algebraMap ℂ (Module.End ℂ (ι → ℂ))).comp φ =
      ψ.comp (algebraMap ℝ (Matrix ι ι ℝ)) := by
    apply RingHom.ext
    intro x
    change algebraMap ℂ _ (φ x) = Matrix.toLin' ((algebraMap ℝ (Matrix ι ι ℝ) x).map φ)
    rw [Matrix.map_algebraMap x φ (map_zero _) rfl]
    have eq : algebraMap ℝ (Matrix ι ι ℂ) x = algebraMap ℂ (Matrix ι ι ℂ) (φ x) := by
      rw [Matrix.algebraMap_eq_diagonal,Matrix.algebraMap_eq_diagonal];rfl
    rw [eq]
    exact (Matrix.toLinAlgEquiv'.commutes (φ x)).symm
  have hv := map_aeval_eq_aeval_map he p A
  rw [ha,map_zero] at hv
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (show (p.map φ).Separable from hp.map).squarefree hv.symm

theorem real_sylvester_resultant {B : Matrix ι ι ℝ} {C : Matrix κ κ ℝ} {q r : ℝ[X]}
    (hq : q.Separable) (hr : r.Separable) (hb : aeval B q = 0) (hc : aeval C r = 0) :
    LinearMap.det (Matrices.sylvester B C) = C.charpoly.resultant B.charpoly := by
  apply (algebraMap ℝ ℂ).injective
  rw [sylvester_det_map,sylvester_resultant_closed _ _ (complex_semisimple hq hb)
    (complex_semisimple hr hc),Matrix.charpoly_map,Matrix.charpoly_map,
    natDegree_map,natDegree_map,resultant_map_map]

theorem real_sylvester_power {B : Matrix ι ι ℝ} {C : Matrix κ κ ℝ} {q r : ℝ[X]} {a : ℕ}
    (hq : q.Separable) (hr : r.Separable) (hb : aeval B q = 0) (hc : aeval C r = 0)
    (hB : B.charpoly = q^a) (hC : C.charpoly = r^a) :
    |LinearMap.det (Matrices.sylvester B C)| = |r.resultant q|^(a^2) := by
  rw [real_sylvester_resultant hq hr hb hc,hB,hC,resultant_pow_left _ _ _ _
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hr.ne_zero)) le_rfl,
    resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq.ne_zero)),
    abs_pow,abs_pow,← pow_mul,sq]

end Matrices.Prescribed
namespace Matrices.Prescribed

open MeasureTheory Polynomial Matrix
open scoped Matrix.Norms.Elementwise ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- At fixed smaller separations the previous blocks supply only an offset.
The factor of the resultant here has multiplicity a². -/
theorem sylvester_volume {B : Matrix ι ι ℝ} {C : Matrix κ κ ℝ} {q r : ℝ[X]} {a : ℕ}
    (hq : q.Separable) (hr : r.Separable) (hb : aeval B q = 0) (hc : aeval C r = 0)
    (hB : B.charpoly = q^a) (hC : C.charpoly = r^a) (h : IsCoprime r q)
    (W : Matrix ι κ ℝ) {T : ℝ} (ht : 0 < T) :
    matrixVolume ι κ {X : Matrix ι κ ℝ | frob (X*C-B*X+W) ≤ T} =
      ENNReal.ofReal ((|r.resultant q|^(a^2))⁻¹) *
        (ENNReal.ofReal T^(Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1}) := by
  let hborel : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hd := real_sylvester_power hq hr hb hc hB hC
  have hn : LinearMap.det (Matrices.sylvester B C) ≠ 0 := by
    rw [← abs_ne_zero,hd]
    exact pow_ne_zero _ (abs_ne_zero.mpr (resultant_ne_zero _ _ h))
  change matrixVolume ι κ ((Matrices.sylvester B C) ⁻¹'
    ((fun X => X + W) ⁻¹' {X | frob X ≤ T})) = _
  rw [@Measure.addHaar_preimage_linearMap _ _ _ _ hborel _ (matrixVolume ι κ) (matrixVolume_isAddHaarMeasure ι κ) _ hn,abs_inv,hd,
    measure_preimage_add_right,frob_volume ι κ ht]

end Matrices.Prescribed
