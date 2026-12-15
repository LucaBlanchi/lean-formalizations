module

public import Matrices.PrescribedFiniteTest
public import Matrices.PrescribedArchNormalize
public import Matrices.PrescribedCancellation

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory LocalOrder Polynomial
open scoped ENNReal
noncomputable section

abbrev LayerGroup (n : ℕ) := GL (Fin n) ℝ × FiniteAdelicGL ℚ n

def layerHaar (n : ℕ) := (realGLHaar (Fin n)).prod (finiteAdelicHaar ℚ n)

variable {K : Type} [Field K] [NumberField K] {n a k N : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

def layerAction : AdelicGL K a →* LayerGroup n where
  toFun h := (archAction (rationalCoords e) (adelicGLProduct K a h).1,
    (finiteCoords e).action (adelicGLProduct K a h).2)
  map_one' := by simp
  map_mul' g h := by simp

theorem layerAction_measurable : Measurable (layerAction e) :=
  ((measurable_archAction (rationalCoords e)).comp
    (adelicGLProduct K a).continuous.fst.measurable).prodMk
    ((finiteCoords e).continuous_action.measurable.comp
      (adelicGLProduct K a).continuous.snd.measurable)

def Representative (m : ℕ) (g : LayerGroup n) :=
  |g.1.val.det| = 1 ∧ g.2.inv ∈ (integralMatrixMap ℚ n).range ∧
    m • g.2.val ∈ (integralMatrixMap ℚ n).range

def LayerTest (B : Matrix (Fin n) (Fin n) ℚ) (T : ℝ) (g : LayerGroup n) :=
  frob (orb (B.map (algebraMap ℚ ℝ)) g.1.val) ≤ T ∧ FiniteTest B g.2

theorem layer_fibre {f : LayerGroup n → ℝ≥0∞} (hf : Measurable f)
    (G : GL (Fin n) ℝ) (c : FiniteAdelicGL ℚ n) :
    (∫⁻ h,f ((G,c) * layerAction e h) ∂canonicalAdelicHaar K a) =
      ∫⁻ x, ∫⁻ y,f (G * archAction (rationalCoords e) x,c * (finiteCoords e).action y)
        ∂finiteAdelicHaar K a ∂archAdelicHaar K a := by
  have hm : Measurable (fun h => f ((G,c) * layerAction e h)) :=
    hf.comp (measurable_const.mul (layerAction_measurable e))
  rw [canonicalAdelicHaar,productAdelicHaar_lintegral _ _ _ hm]
  simp [layerAction]

theorem layer_fibre_normalize {f : LayerGroup n → ℝ≥0∞}
    {m : ℕ} {C : ℝ≥0∞}
    (hc : ∀ g,Representative m g →
      (∫⁻ h,f (g * layerAction e h) ∂canonicalAdelicHaar K a) ≤ C)
    (G : GL (Fin n) ℝ) (c : FiniteAdelicGL ℚ n)
    (hi : c.inv ∈ (integralMatrixMap ℚ n).range ∧ m • c.val ∈ (integralMatrixMap ℚ n).range) :
    (∫⁻ h,f ((G,c) * layerAction e h) ∂canonicalAdelicHaar K a) ≤ C := by
  obtain ⟨x,hx⟩ := archAction_normalize (rationalCoords e) G
  let t := (adelicGLProduct K a).symm (x,1)
  have he : (G,c) * layerAction e t = (G * archAction (rationalCoords e) x,c) := by
    simp [layerAction,t]
  rw [← lintegral_mul_left_eq_self (μ:=canonicalAdelicHaar K a)
    (fun h => f ((G,c) * layerAction e h)) t]
  simp only [map_mul,← mul_assoc,he]
  exact hc _ ⟨hx,hi⟩

end
end Matrices.Prescribed
