module

public import Matrices.PrescribedRealForm
public import Matrices.PrescribedHaar

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {a : ℕ}

theorem toRows_embedding : MeasurableEmbedding (toRows (a := a)) := by
  let f : Rows a → Csq a := fun H => Matrix.of
    (fun i j => (H i (Sum.inl j) : ℂ) + H i (Sum.inr j) * Complex.I)
  have hf : Continuous f := by
    refine continuous_matrix fun i j => ?_
    dsimp [f]
    fun_prop
  refine ⟨rows_bijective.1,(rows_preserving a).measurable,?_⟩
  intro s hs
  have he : toRows '' s = f ⁻¹' s := by
    ext H
    obtain ⟨M,rfl⟩ := rows_bijective.2 H
    rw [rows_bijective.1.mem_set_image,Set.mem_preimage,
      show f (toRows M) = M by ext i j; simp [f,toRows,Complex.re_add_im]]
  rw [he]
  exact hf.measurable hs

theorem toRows_mul (M N : Csq a) : toRows (M*N) = toRows M * realForm N := by
  have he : ∀ H : Rows a,(center H).toRows₁ = H := by
    intro H
    ext i j
    rcases j with j|j <;> rfl
  have h := congrArg Matrix.toRows₁ (realForm_mul M N)
  exact ((he _).symm.trans h).trans (congrArg (fun X : Rows a => X * realForm N) (he (toRows M)))

theorem complexVol_right {N : Csq a} (hn : N.det ≠ 0) :
    (complexVol a).map (fun X => X*N) =
      ENNReal.ofReal ((‖N.det‖^(2*a))⁻¹) • complexVol a := by
  apply toRows_embedding.map_injective
  have he : toRows ∘ (fun X => X*N) = (fun H : Rows a => H * realForm N) ∘ toRows :=
    funext fun _ => toRows_mul _ _
  have hr := rows_preserving a
  have hm : Measurable (fun X => X*N) := (continuous_id.mul continuous_const).measurable
  have hm' : Measurable (fun X : Rows a => X*realForm N) := (continuous_id.matrix_mul continuous_const).measurable
  rw [Measure.map_smul _ hr.measurable.aemeasurable,hr.map_eq,Measure.map_map hr.measurable hm,he,
    ← Measure.map_map hm' hr.measurable,
    hr.map_eq]
  have hu : (realForm N).det ≠ 0 := by rw [realForm_det];positivity
  simpa [realForm_det,abs_of_nonneg (sq_nonneg ‖N.det‖),pow_mul] using
    transport_map (show (1 : Sq a).det ≠ 0 by simp) hu

theorem complex_transpose_volume (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun A : ι → ι → ℂ => fun i j => A j i) := by
  let T : Module.End ℝ (ι → ι → ℂ) :=
    { toFun := fun A i j => A j i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh : T.comp T = LinearMap.id := by ext; rfl
  have hd : (LinearMap.det T)^2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hh, LinearMap.det_id]
  have ha : |LinearMap.det T| = 1 := by
    rcases sq_eq_one_iff.mp hd with h|h <;> simp [h]
  have hn : LinearMap.det T ≠ 0 := abs_ne_zero.mp (ha.trans_ne one_ne_zero)
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map T volume = volume
  let : (volume : Measure (ι → ι → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure (α := fun _ : ι => ι → ℂ) (fun _ => volume)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, ha, inv_one,
    ENNReal.ofReal_one, one_smul]


theorem complexVol_left {N : Csq a} (hn : N.det ≠ 0) :
    (complexVol a).map (fun X => N*X) =
      ENNReal.ofReal ((‖N.det‖^(2*a))⁻¹) • complexVol a := by
  have ht : MeasurePreserving Matrix.transpose (complexVol a) (complexVol a) :=
    complex_transpose_volume (Fin a)
  have he : (fun X => N*X) = Matrix.transpose ∘ ((fun X => X*Nᵀ) ∘ Matrix.transpose) :=
    funext fun _ => by simp
  have hm : Measurable (fun X => X*Nᵀ) := (continuous_id.mul continuous_const).measurable
  rw [he,← Measure.map_map ht.measurable
      (hm.comp ht.measurable),
    ← Measure.map_map hm ht.measurable,
    ht.map_eq,complexVol_right (by rw [det_transpose];exact hn),Measure.map_smul,ht.map_eq,
    det_transpose]; exact ht.measurable.aemeasurable

def complexWeight (A : Csq a) := ENNReal.ofReal (‖A.det‖⁻¹^(2*a))

def complexHaar (a : ℕ) :=
  (2:ℝ≥0∞)^(a*a) • (complexVol a).withDensity complexWeight

theorem measurable_complexWeight : Measurable (complexWeight (a := a)) :=
  (continuous_id.matrix_det.measurable.norm.inv.pow_const _).ennreal_ofReal

theorem complexHaar_transport {P Q : Csq a} (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    MeasurePreserving (fun X => P * X * Q) (complexHaar a) (complexHaar a) := by
  have hf : Measurable (fun X => P * X * Q) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hP : Measurable (fun X => P*X) := (continuous_const.mul continuous_id).measurable
  have hQ : Measurable (fun X => X*Q) := (continuous_id.mul continuous_const).measurable
  have hm : (complexVol a).map (fun X => P * X * Q) =
      (ENNReal.ofReal ((‖P.det‖^(2*a))⁻¹) * ENNReal.ofReal ((‖Q.det‖^(2*a))⁻¹)) •
        complexVol a := by
    rw [show (fun X => P * X * Q) = (fun X => X*Q) ∘ (fun X => P*X) from rfl,
      ← Measure.map_map hQ hP,complexVol_left hp,Measure.map_smul,
      complexVol_right hq,smul_smul]; exact hQ.aemeasurable
  refine ⟨hf,?_⟩
  rw [complexHaar,Measure.map_smul _ hf.aemeasurable]
  congr 1
  refine (weighted_preserving hf measurable_complexWeight ?_ ?_ hm ?_).map_eq
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  intro X
  rw [complexWeight,complexWeight,det_mul,det_mul,norm_mul,norm_mul,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [mul_inv,mul_pow,inv_pow]
  ring

theorem complex_val_embedding : MeasurableEmbedding (Units.val : GL (Fin a) ℂ → Matrix (Fin a) (Fin a) ℂ) := by
  have hr : Set.range (Units.val : GL (Fin a) ℂ → Matrix (Fin a) (Fin a) ℂ) =
      {M : Matrix (Fin a) (Fin a) ℂ | M.det ≠ 0} := by
    ext M
    change IsUnit M ↔ M.det ≠ 0
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have hs : MeasurableSet (Set.range (Units.val : GL (Fin a) ℂ → Matrix (Fin a) (Fin a) ℂ)) := by
    rw [hr]
    exact (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl
  refine ⟨Units.val_injective,measurable_iff_comap_le.mpr le_rfl,?_⟩
  rintro s ⟨t,ht,rfl⟩
  rw [Set.image_preimage_eq_inter_range]
  exact ht.inter hs

def complexGLHaar (a : ℕ) : Measure (GL (Fin a) ℂ) :=
  (complexHaar a).comap Units.val

theorem complexGL_preserving (P Q : GL (Fin a) ℂ) :
    MeasurePreserving (fun A => P*A*Q) (complexGLHaar a) (complexGLHaar a) := by
  have hm := complexHaar_transport (isUnit_iff_ne_zero.mp
      (P.val.isUnit_iff_isUnit_det.mp P.isUnit)) (isUnit_iff_ne_zero.mp
      (Q.val.isUnit_iff_isUnit_det.mp Q.isUnit))
  refine preserving_comap complex_val_embedding hm ?_ ?_ (fun _ => rfl)
  · intro X Y h
    exact P.isUnit.mul_left_cancel (Q.isUnit.mul_right_cancel h)
  · intro A
    exact ⟨P⁻¹*A*Q⁻¹,by simp [mul_assoc]⟩

end
end Matrices.Prescribed

