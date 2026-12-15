module

public import Matrices.AdelicAdditiveRows
public import Matrices.PrescribedRestrictedGL
public import Matrices.PrescribedSmoothMass
public import Matrices.ProductRationalUnfold
public import Matrices.CentralizerUnimodular
public import Matrices.CentralizerVolume

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
variable {r : ℕ} {K : Fin r → Type} [∀ i,Field (K i)] [∀ i, NumberField (K i)]
  {n a : Fin r → ℕ} (e : ∀ i,Fin (n i) ≃ Fin (a i) × FiniteIndex (K i))

def liftedLayers (g : Layers n) (h : ∀ i,AdelicGL (K i) (a i)) : Layers n :=
  fun i => g i * layerAction (e i) (h i)

theorem liftedLayers_measurable (g : Layers n) : Measurable (liftedLayers e g) :=
  by
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul ((layerAction_measurable (e i)).comp (measurable_pi_apply i))

def liftedRational (d : ∀ i,GL (Fin (a i)) (K i)) : BlockGL n ℚ :=
  fun i => restrictedGL (e i) (d i)

theorem liftedRational_injective : Function.Injective (liftedRational e) :=
  fun _ _ he => funext fun i => restrictedGL_injective (e i) (congrFun he i)

theorem liftedLayers_principal (g : Layers n) (h : ∀ i,AdelicGL (K i) (a i))
    (d : ∀ i,GL (Fin (a i)) (K i)) :
    liftedLayers e g (h * productRationalHom
      (fun i => principalGLMap (𝓞 (K i)) (K i) (a i)) d) =
      liftedLayers e g h * fun i => layerPrincipal _ (liftedRational e d i) := by
  funext i
  change g i * layerAction (e i) (h i * principalGLMap (𝓞 (K i)) (K i) (a i) (d i)) = _
  rw [map_mul,layerAction_principal,← mul_assoc]
  rfl

theorem coupled_layers (g : Layers n) {f : Layers n → blockUnipotent n RatA → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ h,∫⁻ u,f (liftedLayers e g h) u ∂adelicUnipotentHaar ℚ n
        ∂Measure.pi (fun i => canonicalAdelicHaar (K i) (a i))) =
      ∫⁻ h in Inv.inv ⁻¹' Set.pi Set.univ (fun i => adelicPrincipalDomain (K i) (a i)),
        ∫⁻ u in adelicUnipotentCell ℚ n,
          ∑' d,∑' v : blockUnipotent n ℚ,
            f (liftedLayers e g h * fun i => layerPrincipal _ (liftedRational e d i))
              (adelicUnipotentDiagonal ℚ n (liftedRational e d) u⁻¹ *
                unipotentMap n (algebraMap ℚ RatA) v)
                ∂adelicUnipotentHaar ℚ n ∂Measure.pi (fun i => canonicalAdelicHaar (K i) (a i)) := by
  let j := fun i => principalGLMap (𝓞 (K i)) (K i) (a i)
  have hj (i) : Function.Injective (j i) := by
    intro x y he
    apply Units.ext
    ext p q
    let w := Classical.choice (inferInstance : Nonempty (InfinitePlace (K i)))
    let _ : Nontrivial (AdeleRing (𝓞 (K i)) (K i)) := ⟨0,1,fun h =>
      (zero_ne_one : (0 : w.Completion) ≠ 1) (congrArg (fun x : AdeleRing (𝓞 (K i)) (K i) => x.1 w) h)⟩
    exact (algebraMap (K i) (AdeleRing (𝓞 (K i)) (K i))).injective
      (congrArg (fun z : AdelicGL (K i) (a i) => z.val p q) he)
  have hK (i) : Countable (K i) := (Module.finBasis ℚ (K i)).equivFun.injective.countable
  have hc (i) : Countable (GL (Fin (a i)) (K i)) := by
    have hm : Countable (Matrix (Fin (a i)) (Fin (a i)) (K i)) := by unfold Matrix;infer_instance
    exact (Units.val_injective (α:=Matrix (Fin (a i)) (Fin (a i)) (K i))).countable
  have H := adelic_coupled_unfold_leftU ℚ n (productRationalHom j)
    (productRationalHom_injective _ hj) (Measure.pi (fun i => canonicalAdelicHaar (K i) (a i)))
    (Set.pi Set.univ (fun i => adelicPrincipalDomain (K i) (a i)))
    (MeasurableSet.univ_pi fun i => adelicPrincipalDomain_measurable _ _)
    (productRationalDomain_exact j _ (fun i => adelicPrincipalDomain_exact (K i) (a i)))
    (liftedRational e) (F:=fun h u => f (liftedLayers e g h) u)
    (hf.comp ((liftedLayers_measurable e g |>.comp measurable_fst).prodMk measurable_snd))
  unfold j at H
  simp_rw [liftedLayers_principal] at H
  exact H

end
end Matrices.Prescribed
