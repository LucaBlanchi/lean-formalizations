module

public import Matrices.AdelicAdditiveLabel
public import Matrices.PrescribedSmoothSum

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
variable {n r : ℕ}

theorem layerVolume_finite (g : LayerGroup n) : layerVolume g ≠ ⊤ := by
  have h : layerVolume g * layerVolume g⁻¹ = 1 := by
    rw [← layerVolume_mul,mul_inv_cancel,← (layerPrincipal n).map_one,layerVolume_principal]
  intro hx
  by_cases hn : layerVolume g⁻¹ = 0
  · rw [hn,mul_zero] at h
    exact zero_ne_one h
  rw [hx,ENNReal.top_mul hn] at h
  exact ENNReal.one_ne_top h.symm

theorem adelicJac_finite (m : Fin r → ℕ) (g : Layers m) : adelicJac m g ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top (layerVolume_finite _))
    (ENNReal.pow_ne_top (layerVolume_finite _))

namespace Factors
variable (F : Factors n r) (w : Columns n r)
  {T D : ℝ} {β : Type}

def smoothMass (T : ℝ) (d : β → BlockGL (F.dims w) ℚ) (g : Layers (F.dims w)) :=
  ∫⁻ u in adelicUnipotentCell ℚ (F.dims w), F.smoothSum w T d g u
    ∂adelicUnipotentHaar ℚ (F.dims w)

theorem smoothMass_upper (ht : 0 ≤ T) (a : F.Inputs w T) (hk : 0 < countActive w)
    (d : β → BlockGL (F.dims w) ℚ) (hd : Function.Injective d)
    (hc : ∀ b i,(d b i).val * F.standardBlock w i = F.standardBlock w i * (d b i).val)
    (g : Layers (F.dims w)) (b : Fin (countActive w) → Fin (countActive w) → ℝ≥0∞)
    (he : ∀ i j : Fin (countActive w), j.val=i.val+1 →
      F.labelCost w i j (g i) (g j) (testRadius n T) ≤
        ENNReal.ofReal (2*testRadius n T)^(F.dims w i * F.dims w j)* b i j) :
    F.smoothMass w T d g ≤
      (overlapCost n : ℝ≥0∞) * (ENNReal.ofReal (2*testRadius n T)^
        (∑ p : UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) *
        adjacentProduct b) := by
  refine le_trans ?_ (mul_le_mul_right (F.offWeight_majorize w a hk g _ b he) _)
  rw [← lintegral_const_mul' _ _ (adelicJac_finite _ _),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_mono
  intro u
  rw [F.smoothSum_eq]
  exact F.moved_majorant w ht a d hd hc g u

theorem smoothMass_support (ht : 0 ≤ T)
    (hb : ∀ a : F.Inputs w T,BoundedWindow (F.dims w) n D (inputGL a))
    (d : β → BlockGL (F.dims w) ℚ)
    (hc : ∀ b i,(d b i).val * F.standardBlock w i = F.standardBlock w i * (d b i).val)
    (g : Layers (F.dims w)) (h : F.smoothMass w T d g ≠ 0) :
    F.layerSupport w D (testRadius n T) g := by
  by_contra he
  apply h
  have H (u) : F.smoothSum w T d g u = 0 :=
    Classical.byContradiction fun hh => he (F.smoothSum_support w ht hb d hc g u hh)
  simp only [smoothMass,H,lintegral_zero]

end Factors
end
end Matrices.Prescribed
