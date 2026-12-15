module

public import Matrices.CentralizerShort
public import Matrices.AdelicAdditiveArchDet

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_finite_loss (v : HeightOneSpectrum (𝓞 K))
    (z : (AdeleRing (𝓞 K) K)ˣ) (hz : z.val.1 = 1)
    (hi : z.val.2 ∈ (additiveIntegralMap (𝓞 K) K).range) (hs : z.val ∈ additiveSmall v) :
    (v.asIdeal.absNorm : ℝ≥0∞) * ENNReal.ofReal (adelicScalarModule z) ≤ 1 := by
  let μ := additiveAdeleHaar (𝓞 K) K
  let e : AdeleRing (𝓞 K) K ≃+ AdeleRing (𝓞 K) K := {
    toFun := fun x => z.val * x
    invFun := fun x => z.inv * x
    map_add' := mul_add z.val
    left_inv := fun x => by dsimp only;rw [← mul_assoc,z.inv_val,one_mul]
    right_inv := fun x => by dsimp only;rw [← mul_assoc,z.val_inv,one_mul] }
  have he := additive_image_scale _ (additiveAdeleHaar_cell (𝓞 K) K) e
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) (additiveBox K 1)
  have he' : ⇑e = fun x => z.val*x := rfl
  rw [he'] at he
  have hh : (fun x => z.val*x) '' additiveBox K 1 ⊆ additiveBox K 1 ∩ additiveSmall v := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨?_,(additiveIntegralMap (𝓞 K) K).range.mul_mem hi hx.2⟩,?_⟩
    · change additiveInfinityHomeomorph K (z.val.1*x.1) ∈ _
      rw [hz,one_mul]
      exact hx.1
    have hu := additive_finite_membership.mp hx.2 v
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hu
    change Valued.v (z.val.2 v * x.2 v) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (bot_le) hu) hs
  have hv := (mul_le_mul_right (measure_mono (μ:=μ) hh)
    (v.asIdeal.absNorm:ℝ≥0∞)).trans (centralizer_box_small v 1)
  have hp : μ (additiveBox K 1) ≠ 0 := by
    have hb := additiveBox_bound K 1
    rw [ENNReal.coe_one,one_pow,mul_one] at hb
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr
      (adelicSqrtDiscr_ne_top K))) hb).ne'
  have hf : μ (additiveBox K 1) ≠ ∞ := by
    unfold μ
    rw [additiveBox_volume]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (adelicSqrtDiscr_ne_zero K)) (by finiteness)
  apply (ENNReal.mul_le_mul_iff_left hp hf).mp
  rw [one_mul,mul_assoc,adelicScalarModule_apply]
  apply le_trans _ hv
  apply mul_le_mul_right
  rw [he]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

theorem centralizer_scalar_loss (v : HeightOneSpectrum (𝓞 K))
    (z : (AdeleRing (𝓞 K) K)ˣ)
    (hi : z.val.2 ∈ (additiveIntegralMap (𝓞 K) K).range) (hs : z.val ∈ additiveSmall v) :
    (v.asIdeal.absNorm : ℝ≥0∞) * ENNReal.ofReal (adelicScalarModule z) ≤
      additiveArchWeight (additiveArchUnit z).val := by
  have hfst_val_inv := congrArg Prod.fst z.val_inv
  have hfst_inv_val := congrArg Prod.fst z.inv_val
  have hsnd_val_inv := congrArg Prod.snd z.val_inv
  have hsnd_inv_val := congrArg Prod.snd z.inv_val
  let a : (AdeleRing (𝓞 K) K)ˣ := {
    val := (z.val.1,1)
    inv := (z.inv.1,1)
    val_inv := Prod.ext (hfst_val_inv) (one_mul _)
    inv_val := Prod.ext (hfst_inv_val) (one_mul _) }
  let f : (AdeleRing (𝓞 K) K)ˣ := {
    val := (1,z.val.2)
    inv := (1,z.inv.2)
    val_inv := Prod.ext (one_mul _) (hsnd_val_inv)
    inv_val := Prod.ext (one_mul _) (hsnd_inv_val) }
  have af : z = f*a := by
    apply Units.ext
    apply Prod.ext
    · exact (one_mul _).symm
    · exact (mul_one _).symm
  have hf := centralizer_finite_loss v f rfl hi hs
  have hfa : 0 < adelicScalarModule f := adelicAdditiveModule_pos (n:=1)
    (additiveDiag (fun _ => f))
  have ha : adelicScalarModule a = (additiveArchWeight (additiveArchUnit z).val).toReal :=
    additiveScalar_arch a ⟨1,map_one _⟩ ⟨1,map_one _⟩
  rw [congrArg adelicScalarModule af,map_mul,ENNReal.ofReal_mul hfa.le,← mul_assoc,ha]
  exact (mul_le_of_le_one_left' hf).trans ENNReal.ofReal_toReal_le

theorem centralizer_archdet (g : AdelicGL K n) :
    additiveArchWeight (additiveArchUnit (GeneralLinearGroup.det g)).val =
      additiveArchDet (adelicGLProduct K n g).1 := by
    unfold additiveArchWeight additiveArchDet
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      let p : mixedEmbedding.mixedSpace K →+* ℝ :=
        ⟨⟨⟨fun x => x.1 i,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
      let f : AdeleRing (𝓞 K) K →+* ℝ := p.comp
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
          (RingHom.fst _ (FiniteAdeleRing (𝓞 K) K)))
      exact congrArg (fun x : ℝ => ENNReal.ofReal ‖x‖) (f.map_det g.val)
    · apply Finset.prod_congr rfl
      intro i _
      let p : mixedEmbedding.mixedSpace K →+* ℂ :=
        ⟨⟨⟨fun x => x.2 i,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩
      let f : AdeleRing (𝓞 K) K →+* ℂ := p.comp
        ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
          (RingHom.fst _ (FiniteAdeleRing (𝓞 K) K)))
      exact congrArg (fun x : ℂ => (ENNReal.ofReal ‖x‖)^2) (f.map_det g.val)

set_option maxHeartbeats 800000 in
theorem centralizer_matrix_loss (v : HeightOneSpectrum (𝓞 K))
    (g : AdelicGL K n) (hi : ∀ i j, (g.val i j).2 ∈ (additiveIntegralMap (𝓞 K) K).range)
    (hs : g.val.det ∈ additiveSmall v) :
    (v.asIdeal.absNorm : ℝ≥0∞) * ENNReal.ofReal (adelicAdditiveModule g) ≤
      additiveArchDet (adelicGLProduct K n g).1 := by
  rw [adelicAdditiveModule_det,←centralizer_archdet]
  refine centralizer_scalar_loss v (GeneralLinearGroup.det g) ?_ hs
  choose A ha using hi
  let f := RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  refine ⟨(Matrix.of A).det,?_⟩
  have he : (additiveIntegralMap (𝓞 K) K).mapMatrix (Matrix.of A) = f.mapMatrix g.val :=
    Matrix.ext ha
  exact ((additiveIntegralMap (𝓞 K) K).map_det (Matrix.of A)).trans
    ((congrArg Matrix.det he).trans (f.map_det g.val).symm)

end
end Matrices
