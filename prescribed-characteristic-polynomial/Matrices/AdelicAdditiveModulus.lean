module

public import Matrices.AdelicAdditiveAction
public import Matrices.AdelicPrincipalDomain

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem adelicImageVolume_one : adelicImageVolume (1 : AdelicGL K n) = 1 :=
  adelicImageVolume_of_diagonal 1 ⟨1,by ext i j;simp [Matrix.one_apply]⟩

theorem adelicImageVolume_ne_zero (g : AdelicGL K n) : adelicImageVolume g ≠ 0 := by
  intro h
  have hh := adelicImageVolume_mul g g⁻¹
  rw [mul_inv_cancel,adelicImageVolume_one,h,zero_mul] at hh
  exact one_ne_zero hh

theorem adelicImageVolume_ne_top (g : AdelicGL K n) : adelicImageVolume g ≠ ∞ := by
  intro h
  have hh := adelicImageVolume_mul g g⁻¹
  rw [mul_inv_cancel,adelicImageVolume_one,h,ENNReal.top_mul (adelicImageVolume_ne_zero _)] at hh
  exact ENNReal.one_ne_top hh

theorem adelicImageVolume_measurable :
    Measurable (adelicImageVolume (K:=K) (n:=n)) := by
  let f (z : AdelicGL K n × AdelicVector K n) := (adelicVectorAction z.1).symm z.2
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    change Continuous (fun z : AdelicGL K n × AdelicVector K n => ∑ j, z.1.inv i j * z.2 j)
    exact continuous_finsetSum _ (fun j _ => ((continuous_apply_apply i j).comp
      ((Units.continuous_val (M := MatrixAdeles K n)).comp continuous_fst.inv)).mul ((continuous_apply j).comp continuous_snd))
  have hm : MeasurableSet (adelicVectorCell K n) :=
    exactCell_product_measurable (Fin n) (additiveAdeleCell_measurable (𝓞 K) K)
  have he : adelicImageVolume (K:=K) (n:=n) =
      fun g => adelicVectorHaar K n (Prod.mk g ⁻¹' (f ⁻¹' adelicVectorCell K n)) := by
    funext g
    exact congrArg (adelicVectorHaar K n) ((adelicVectorAction g).toEquiv.image_eq_preimage_symm _)
  rw [he]
  exact measurable_measure_prodMk_left (hc.measurable hm)

def adelicAdditiveModule : AdelicGL K n →* ℝ where
  toFun g := (adelicImageVolume g).toReal
  map_one' := by rw [adelicImageVolume_one,ENNReal.toReal_one]
  map_mul' g h := by rw [adelicImageVolume_mul,ENNReal.toReal_mul]

theorem adelicAdditiveModule_pos (g : AdelicGL K n) : 0 < adelicAdditiveModule g :=
  ENNReal.toReal_pos (adelicImageVolume_ne_zero g) (adelicImageVolume_ne_top g)

theorem adelicAdditiveModule_measurable :
    Measurable (adelicAdditiveModule (K:=K) (n:=n)) :=
  adelicImageVolume_measurable.ennreal_toReal

theorem adelicAdditiveModule_principal (g : principalGL (𝓞 K) K n) :
    adelicAdditiveModule g.val = 1 := by
  obtain ⟨A,hA⟩ := g.property
  change (adelicImageVolume g.val).toReal = 1
  rw [adelicImageVolume_of_diagonal _ ⟨A,congrArg Units.val hA⟩,ENNReal.toReal_one]

theorem adelicAdditiveModule_band (a b : ℝ) :
    MeasurableSet {g : AdelicGL K n | a ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < b} :=
  adelicAdditiveModule_measurable measurableSet_Ico

end
end Matrices
