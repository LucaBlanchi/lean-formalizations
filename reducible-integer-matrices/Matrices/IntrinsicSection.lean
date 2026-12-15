module

public import Matrices.BinaryFour
public import Matrices.LineAsymptotic
public import Matrices.WeightedSylvester

@[expose] public section

namespace Matrices
open Matrix Submodule MeasureTheory Module
noncomputable section

variable {n : ℕ}

theorem sectionMatrix_range (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ z, sectionMatrix l Q z = A) ↔
      ∀ x ∈ sectionSpan l Q, A.toEuclideanLin x ∈ sectionSpan l Q := by
  have he (j) : A.toEuclideanLin (WithLp.toLp 2 (Q.col j)) = WithLp.toLp 2 ((A*Q).col j) := rfl
  constructor
  · rintro ⟨z,rfl⟩ x hx
    have hh : sectionMatrix l Q z * Q = Q * entryMat l (fun a => z a) := by
      change Q * entryMat l _ * Qᵀ * Q = _
      rw [Matrix.mul_assoc,hq,Matrix.mul_one]
    have hb : (entryMat l (fun a => z a)).BlockTriangular l := by
      intro i j hij
      simp [entryMat,hij.not_ge]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      rw [he,hh]
      exact sectionSpan_mul_le l Q hb (subset_span ⟨j,hj,rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact smul_mem _ _ hx
  · intro h
    let B := Qᵀ * A * Q
    have hb : B.BlockTriangular l := by
      intro i j hij
      have hh (z : RealVector n) (hz : z ∈ sectionSpan l Q) :
          (Qᵀ.toEuclideanLin z) i = 0 := by
        induction hz using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k,hk,rfl⟩ := hx
          change l k = 0 at hk
          change (Qᵀ * Q) i k = 0
          rw [hq,Matrix.one_apply_ne (by intro h; subst i; omega)]
        | zero => simp
        | add x y _ _ hx hy => simp [hx,hy]
        | smul a x _ hx => simp [hx]
      have h' := h _ (subset_span (R := ℝ) ⟨j,show l j = 0 by omega,rfl⟩)
      rw [he] at h'
      unfold B
      rw [Matrix.mul_assoc]
      exact hh _ h'
    let z : SectionSpace l := WithLp.toLp 2 (fun a => B a.val.1 a.val.2)
    have hz : entryMat l (fun a => z a) = B := by
      ext i j
      rcases le_or_gt (l i) (l j) with h|h
      · simp [entryMat,z,h]
      · simp [entryMat,h.not_ge,hb h]
    have hq' := (mem_orthogonalGroup_iff _ ℝ).mp ((mem_orthogonalGroup_iff' _ ℝ).mpr hq)
    refine ⟨z,?_⟩
    change Q * entryMat l (fun a => z a) * Qᵀ = A
    rw [hz]
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq',Matrix.one_mul,Matrix.mul_assoc,hq',Matrix.mul_one]

abbrev FullMatrixSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

def matrixCoordinates (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] FullMatrixSpace n :=
  matrix_vec_equiv.trans ((PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).toLinearEquiv).symm

theorem matrixCoordinates_norm (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖matrixCoordinates n A‖ = frob A := by
  apply (sq_eq_sq₀ (norm_nonneg _) (frob_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frob_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

def invariantMatrices (W : Submodule ℝ (RealVector n)) : Submodule ℝ (FullMatrixSpace n) where
  carrier := {z | ∀ x ∈ W, ((matrixCoordinates n).symm z).toEuclideanLin x ∈ W}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro x y hx hy v hv
    rw [map_add,map_add,LinearMap.add_apply]
    exact W.add_mem (hx v hv) (hy v hv)
  smul_mem' := by
    intro c x hx v hv
    rw [map_smul,map_smul,LinearMap.smul_apply]
    exact W.smul_mem c (hx v hv)

def intrinsicSectionVolume (b : Body) (W : Submodule ℝ (RealVector n)) :=
  volume.real {z : invariantMatrices W | (matrixCoordinates n).symm z.val ∈ matrixBody b 1}

theorem sectionVolume_intrinsic (l : Fin n → Fin 2) (b : Body)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Qᵀ*Q = 1) :
    sectionVolume l b (sectionSpan l Q) = intrinsicSectionVolume b (sectionSpan l Q) ∧
    finrank ℝ (invariantMatrices (sectionSpan l Q)) = Fintype.card (FlagEntry l) := by
  let W := sectionSpan l Q
  let f := (matrixCoordinates n).toLinearMap.comp (sectionMatrix l Q)
  have hmem (z) : f z ∈ invariantMatrices W := by
    change ∀ x ∈ W, ((matrixCoordinates n).symm (matrixCoordinates n (sectionMatrix l Q z))).toEuclideanLin x ∈ W
    rw [LinearEquiv.symm_apply_apply]
    exact (sectionMatrix_range l hq _).mp ⟨z,rfl⟩
  let g : SectionSpace l →ₗᵢ[ℝ] invariantMatrices W :=
    { f.codRestrict _ hmem with
      norm_map' := by
        intro z
        change ‖matrixCoordinates n (sectionMatrix l Q z)‖ = _
        rw [matrixCoordinates_norm,sectionMatrix_frob l hq] }
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := (sectionMatrix_range l hq ((matrixCoordinates n).symm z.val)).mpr z.property
    refine ⟨x,Subtype.ext ?_⟩
    change matrixCoordinates n (sectionMatrix l Q x) = z.val
    rw [hx,LinearEquiv.apply_symm_apply]
  let e := LinearIsometryEquiv.ofSurjective g hg
  refine ⟨?_,e.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace⟩
  let K := {z : invariantMatrices W | (matrixCoordinates n).symm z.val ∈ matrixBody b 1}
  have he : e ⁻¹' K = orthogonalSection l Q b 1 := by
    ext z
    change (matrixCoordinates n).symm (matrixCoordinates n (sectionMatrix l Q z)) ∈ matrixBody b 1 ↔ _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [sectionVolume_eq _ _ hq,← he,measureReal_def,intrinsicSectionVolume,measureReal_def,
    e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

end
end Matrices

namespace Matrices
open Matrix Submodule MeasureTheory Module Metric
noncomputable section

variable {n : ℕ}

theorem lineSection_intrinsic (hn : 0 < n) (b : Body) (u : RealVector n) (hu : ‖u‖ = 1) :
    sectionVolume (lineLevel n) b (ℝ ∙ u) = intrinsicSectionVolume b (ℝ ∙ u) ∧
    finrank ℝ (invariantMatrices (ℝ ∙ u)) = n^2-n+1 := by
  let i : Fin n := ⟨0,hn⟩
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let e := localRotation (d i) u
  have he : e (d i) = u := localRotation_apply ((d.orthonormal.1 i).trans hu.symm)
  have h := sectionVolume_intrinsic (lineLevel n) b (rotationMatrix_orthogonal e)
  rw [sectionSpan_rotation,lineLevel_zero hn,Set.image_singleton,lineLevel_card hn] at h
  have he' : e (EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩) = u := he
  rwa [he'] at h

theorem lineAngularMass_intrinsic (hn : 0 < n) (b : Body) :
    lineAngularMass n b = ∫ u : sphere (0:RealVector n) 1,
      intrinsicSectionVolume b (ℝ ∙ u.val) ∂(volume : Measure (RealVector n)).toSphere := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => (lineSection_intrinsic hn b u.val (norm_eq_of_mem_sphere u)).1)

theorem planeSection_intrinsic {l : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hl : {k | l k = 0} = {i,j}) (b : Body) (W : PlaneSpace n) :
    sectionVolume l b W.carrier = intrinsicSectionVolume b W.carrier ∧
    finrank ℝ (invariantMatrices W.carrier) = Fintype.card (FlagEntry l) := by
  let a := (stdOrthonormalBasis ℝ W.carrier).reindex (finCongr W.dim)
  let u := (a 0).val
  let v := (a 1).val
  have hu : ‖u‖ = 1 := a.orthonormal.1 0
  have hv : ‖v‖ = 1 := a.orthonormal.1 1
  have ho : inner ℝ u v = 0 := a.orthonormal.2 (by decide : (0:Fin 2) ≠ 1)
  have hspan : span ℝ ({u,v} : Set (RealVector n)) = W.carrier := by
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ((binaryArea_rank ?_).trans W.dim.symm)
    · exact Set.insert_subset (a 0).property (Set.singleton_subset_iff.mpr (a 1).property)
    · simp [binaryArea,hu,hv,ho]
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨e,he,he'⟩ := isometry_pair ((d.orthonormal.1 i).trans hu.symm)
    ((d.orthonormal.1 j).trans hv.symm) (d.orthonormal.2 hij) ho
  have hs : sectionSpan l (rotationMatrix e) = W.carrier := by
    rw [sectionSpan_rotation,hl,Set.image_insert_eq,Set.image_singleton]
    change span ℝ {e (d i),e (d j)} = _
    rw [he,he',hspan]
  have h := sectionVolume_intrinsic l b (rotationMatrix_orthogonal e)
  rwa [hs] at h

theorem planeAverage_intrinsic (hn : 2 ≤ n) {l : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hl : {k | l k = 0} = {i,j}) (b : Body) :
    planeAverage (sectionVolume l b) = ∫ W : PlaneSpace n, intrinsicSectionVolume b W.carrier
      ∂planeProbability n := by
  rw [planeAverage_eq_integral hn _ (sectionVolume_nonneg l b) (continuousAt_planeVolume hij hl b)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun W => (planeSection_intrinsic hij hl b W).1)

end
end Matrices

namespace Matrices
open Real MeasureTheory Metric

theorem planeBall_one : planeBall 1 = 2 := by
  rw [planeBall,measureReal_def,← volume_unit_ball_of_finrank (E := ℝ) (by simp : Module.finrank ℝ ℝ = 1),
    Real.volume_ball,ENNReal.toReal_ofReal (by norm_num),mul_one]

theorem planeBall_two : planeBall 2 = π := by
  rw [planeBall,measureReal_def,EuclideanSpace.volume_ball_fin_two,ENNReal.ofReal_one,
    one_pow,one_mul,ENNReal.toReal_ofReal Real.pi_pos.le]

theorem planeConstant_formula {n : ℕ} (hn : 2 < n) :
    planeConstant n = 1 / (n:ℝ) * n.choose 2 *
      (planeBall (n-1) * planeBall n * realZetaNat 2 /
        (planeBall 1 * planeBall 2 * realZetaNat (n-1) * realZetaNat n)) := by
  have he : realZetaNat 2 = π^2/6 := hasSum_zeta_two.tsum_eq
  have hchoose : (n.choose 2:ℝ) * 2 = n * ((n:ℝ)-1) := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n)]
    exact_mod_cast (show n.choose 2 * 2 = n * (n-1) by
      rw [Nat.choose_two_right,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)])
  have h₀ : 0 < (n:ℝ) := by positivity
  have h₁ := realZetaNat_pos (n := n-1) (by omega)
  have h₂ := realZetaNat_pos (n := n) (by omega)
  have h₃ := Real.pi_pos
  rw [planeConstant,planeBall_one,planeBall_two,he,
    show (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 by linarith]
  field_simp
  ring

end Matrices
