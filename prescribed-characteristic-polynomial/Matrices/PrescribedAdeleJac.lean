module

public import Matrices.PrescribedRatUpper
public import Matrices.PrescribedCompactCell
public import Matrices.AdelicAdditiveFiniteScalar

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {n : ℕ}

def layerPrincipal (n : ℕ) : GL (Fin n) ℚ →* LayerGroup n :=
  (GeneralLinearGroup.map (algebraMap ℚ ℝ)).prod
    ((MonoidHom.snd _ _).comp ((adelicGLProduct ℚ n).toMonoidHom.comp
      (principalGLMap (𝓞 ℚ) ℚ n)))

def layerVolume (g : LayerGroup n) :=
  ENNReal.ofReal |g.1.val.det| * finiteVolume g.2

theorem layerVolume_mul (g h : LayerGroup n) :
    layerVolume (g*h) = layerVolume g * layerVolume h := by
  change ENNReal.ofReal |(g.1.val*h.1.val).det| * finiteVolume (g.2*h.2) = _
  rw [finiteVolume_mul,Matrix.det_mul,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
  unfold layerVolume
  ac_rfl

theorem layerVolume_principal (g : GL (Fin n) ℚ) :
    layerVolume (layerPrincipal n g) = 1 := by
  change ENNReal.ofReal |(g.val.map (algebraMap ℚ ℝ)).det| * finiteVolume (principalFinite g) = _
  have h := finiteVolume_principal g
  rw [RingHom.map_det] at h
  exact h

theorem layerVolume_integral (g : LayerGroup n) (hg : g.2 ∈ IntegralFiniteGL ℚ n) :
    layerVolume g = ENNReal.ofReal |g.1.val.det| := by
  have he : finiteVolume g.2 = 1 := le_antisymm
    (finiteVolume_upper_integral _ ((finiteIntegral_entries _).mp hg.1))
    (finiteVolume_lower _ ((finiteIntegral_entries _).mp hg.2))
  rw [layerVolume,he,mul_one]

variable {r : ℕ} (m : Fin r → ℕ)

def adelicJac (g : Layers m) := ∏ p : UpperPair r,
  layerVolume (g p.val.1) ^ m p.val.2 * layerVolume (g p.val.2)⁻¹ ^ m p.val.1

theorem adelicJac_principal (g : Layers m) (d : BlockGL m ℚ) :
    adelicJac m (g * fun i => layerPrincipal _ (d i)) = adelicJac m g := by
  simp only [adelicJac,Pi.mul_apply,_root_.mul_inv_rev,← map_inv,layerVolume_mul,
    layerVolume_principal,one_mul,mul_one]

theorem adelicJac_integral (g : DiagGroup m) (d : ∀ i,FiniteAdelicGL ℚ (m i))
    (hd : d ∈ compactDiag m) :
    adelicJac m (layersJoin m (g,d)) = parJac m (diagVal m g) := by
  unfold adelicJac parJac flagCrossDensity
  apply Finset.prod_congr rfl
  intro p _
  rw [layerVolume_integral _ (hd _ (Set.mem_univ _)),
    layerVolume_integral _ ((IntegralFiniteGL ℚ _).inv_mem (hd _ (Set.mem_univ _))),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (abs_nonneg _),
    ENNReal.ofReal_pow (abs_nonneg _)]
  simp only [diagVal,layersJoin,Prod.fst_inv,← Matrix.coe_units_inv]

theorem finiteVolume_measurable : Measurable (finiteVolume (K:=ℚ) (a:=n)) := by
  let G := fun g : FiniteAdelicGL ℚ n => (adelicGLProduct ℚ n).symm (1,g)
  have he : finiteVolume = fun g : FiniteAdelicGL ℚ n => adelicImageVolume (G g) := by
    funext g
    rw [adelicImageVolume_restrict (LinearEquiv.refl ℚ (Fin n → ℚ))]
    simp [G]
  rw [he]
  exact adelicImageVolume_measurable.comp
    ((adelicGLProduct ℚ n).symm.continuous.measurable.comp (measurable_const.prodMk measurable_id))

theorem layerVolume_measurable : Measurable (layerVolume (n:=n)) :=
  (continuous_abs.measurable.comp (continuous_id.matrix_det.measurable.comp
    (real_val_embedding.measurable.comp measurable_fst))).ennreal_ofReal.mul
      (finiteVolume_measurable.comp measurable_snd)

theorem adelicJac_measurable : Measurable (adelicJac m) :=
  Finset.measurable_prod _ fun p _ =>
    ((layerVolume_measurable.comp (measurable_pi_apply p.val.1)).pow_const _).mul
      ((layerVolume_measurable.comp (measurable_pi_apply p.val.2).inv).pow_const _)

end
end Matrices.Prescribed
