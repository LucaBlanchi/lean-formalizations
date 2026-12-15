module

public import Matrices.PrescribedWindowAt
public import Matrices.PrescribedParRight
public import Matrices.PrescribedFiniteRight

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {r : ℕ} (m : Fin r → ℕ)

instance layerHaar_right (n : ℕ) : (layerHaar n).IsMulRightInvariant := by
  unfold layerHaar
  infer_instance

instance layersHaar_right : (layersHaar m).IsMulRightInvariant := by
  unfold layersHaar
  infer_instance

def windowMassAt (η : GL (BlockIndex m) ℚ) :=
  ∫⁻ g,∫⁻ u,windowAt m η g u ∂adelicUnipotentHaar ℚ m ∂layersHaar m

theorem windowAt_diag (η : GL (BlockIndex m) ℚ) (d : BlockGL m ℚ)
    (g : Layers m) (u : blockUnipotent m RatA) :
    windowAt m (blockGL m d * η) g u =
      windowAt m η (g * fun i => layerPrincipal _ (d i)) (adelicUnipotentDiagonal ℚ m d u) := by
  unfold windowAt
  rw [parAmbient_diag,adelicJac_principal,map_mul,mul_assoc]

private theorem shift_mass {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Group X] [MeasurableMul X] {μ : Measure X} {ν : Measure Y} [μ.IsMulRightInvariant]
    {F G : X → Y → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) (D : X) {v : Y → Y}
    (hv : MeasurePreserving v ν ν)
    (he : ∀ x y, F x y = G (x*D) (v y)) :
    (∫⁻ x,∫⁻ y,F x y ∂ν ∂μ) = ∫⁻ x,∫⁻ y,G x y ∂ν ∂μ := by
  refine Eq.trans ?_ (lintegral_mul_right_eq_self (μ:=μ) (fun x => ∫⁻ y,G x y ∂ν) D)
  apply lintegral_congr
  intro x
  have hm : Measurable (G (x*D)) := hG.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_congr (he x)).trans (hv.lintegral_comp hm)

theorem windowMassAt_diag (η : GL (BlockIndex m) ℚ) (d : BlockGL m ℚ) :
    windowMassAt m (blockGL m d * η) = windowMassAt m η := by
  exact shift_mass (μ:=layersHaar m) (ν:=adelicUnipotentHaar ℚ m)
    (F:=windowAt m (blockGL m d * η)) (G:=windowAt m η)
    (measurable_windowAt m η) (fun i => layerPrincipal _ (d i))
    (adelicUnipotentDiagonal_preserving ℚ m d) (windowAt_diag m η d)

theorem windowMassAt_upper (η : GL (BlockIndex m) ℚ) (v : blockUnipotent m ℚ) :
    windowMassAt m (v.val * η) = windowMassAt m η := by
  unfold windowMassAt
  apply lintegral_congr
  intro g
  rw [← lintegral_mul_right_eq_self (μ:=adelicUnipotentHaar ℚ m)
    (windowAt m η g) (unipotentMap m (algebraMap ℚ RatA) v)]
  apply lintegral_congr
  intro u
  unfold windowAt
  rw [parAmbient_upper,map_mul,mul_assoc]

end
end Matrices.Prescribed
