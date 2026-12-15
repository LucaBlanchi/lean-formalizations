module

public import Matrices.AdelicCoupledLeft
public import Matrices.PrescribedMovedMajorant
public import Matrices.PrescribedWindowLower

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {T D : ℝ} {β : Type}

def smooth (T : ℝ) (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA) :=
  ∑' a : F.Inputs w T,windowAt (F.dims w) (inputGL a)⁻¹ g u

theorem smooth_measurable (T : ℝ) : Measurable (Function.uncurry (F.smooth w T)) :=
  Measurable.tsum (fun a : F.Inputs w T => measurable_windowAt _ (inputGL a)⁻¹)

theorem smooth_layer_support (ht : 0 ≤ T)
    (hb : ∀ a : F.Inputs w T,BoundedWindow (F.dims w) n D (inputGL a))
    (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA)
    (h : F.smooth w T g u ≠ 0) : F.layerSupport w D (testRadius n T) g := by
  by_contra he
  apply h
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  unfold windowAt
  have hh : parAmbient (F.dims w) g u * ambientPrincipal _ (inputGL a)⁻¹ ∉
      {z | smallAmbient (∑ i,F.dims w i) z} := by
    intro hz
    rw [Set.mem_ofPred,inputs_size a] at hz
    exact he ⟨hb a g u hz,test_diagonal _ (input_data a) g u
      (F.input_test w ht a (inputGL a) hz)⟩
  rw [Set.indicator_of_notMem hh,mul_zero]

theorem smooth_lower (T : ℝ) :
    (typeCount F w T : ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤
      qrSphereMass n * ∫⁻ g,∫⁻ u,F.smooth w T g u
        ∂adelicUnipotentHaar ℚ (F.dims w) ∂layersHaar (F.dims w) := by
  let M := F.dims w
  let W := fun (a : F.Inputs w T) => windowAt M (inputGL a)⁻¹
  have hm (a) : Measurable (Function.uncurry (W a)) := measurable_windowAt _ _
  have hx (g : Layers M) : (∫⁻ u,F.smooth w T g u ∂adelicUnipotentHaar ℚ M) =
      ∑' a, ∫⁻ u,W a g u ∂adelicUnipotentHaar ℚ M :=
    lintegral_tsum (f := fun a => W a g)
      (fun a => ((hm a).comp (measurable_const.prodMk measurable_id)).aemeasurable)
  have hy : (∫⁻ g,∫⁻ u,F.smooth w T g u ∂adelicUnipotentHaar ℚ M ∂layersHaar M) =
      ∑' a, windowMassAt M (inputGL (F:=F) (w:=w) (T:=T) a)⁻¹ := by
    simp_rw [hx]
    exact lintegral_tsum (f := fun a g => ∫⁻ u,W a g u ∂adelicUnipotentHaar ℚ M)
      (fun a => (hm a).lintegral_prod_right'.aemeasurable)
  rw [hy,← ENNReal.tsum_mul_left,← F.inputs_card w T,
    ← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,tsum_fintype]
  apply Finset.sum_le_sum
  intro a _
  have H := window_mass_lower M (inputGL a)
  unfold M at H
  rw [inputs_size a] at H
  exact H

end
end Matrices.Prescribed.Factors
