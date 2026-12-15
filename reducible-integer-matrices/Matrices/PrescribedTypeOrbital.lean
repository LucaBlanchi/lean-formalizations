module

public import Matrices.PrescribedCoupledLayers
public import Matrices.PrescribedProductOrbital

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix Polynomial LocalOrder
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3500000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {T D : ℝ}

local instance active_irred (i : Fin r) : Fact (Irreducible (F.p i)) := ⟨F.irred _⟩

abbrev activeField (s : Fin (countActive w)) := AdjoinRoot (F.p (primary w s))

def activeIndices (s : Fin (countActive w)) :
    Fin (F.dims w s) ≃ Fin (length w s) × FiniteIndex (F.activeField w s) :=
  rootIndices (F.monic (primary w s)) (length w s)

theorem liftedRational_commutes
    (b : ∀ i,GL (Fin (length w i)) (F.activeField w i)) (i : Fin (countActive w)) :
    (liftedRational (F.activeIndices w) b i).val * F.standardBlock w i =
      F.standardBlock w i * (liftedRational (F.activeIndices w) b i).val :=
  restrictedGL_commutes (F.activeIndices w i) (b i) (F.standardBlock w i)
    (AdjoinRoot.root (F.p (primary w i))) (standardRoot_apply (F.monic _) _)

def smoothLayer (T : ℝ) (g : Layers (F.dims w)) :=
  ∫⁻ u,F.smooth w T g u ∂adelicUnipotentHaar ℚ (F.dims w)

theorem smoothLayer_test (ht : 0 ≤ T)
    (hb : ∀ a : F.Inputs w T,BoundedWindow (F.dims w) n D (inputGL a))
    (g : Layers (F.dims w)) (h : F.smoothLayer w T g ≠ 0) :
    ∀ i,LayerTest (F.standardBlock w i) (testRadius n T) (g i) := by
  by_contra he
  apply h
  have H (u) : F.smooth w T g u = 0 :=
    Classical.byContradiction fun hh => he (F.smooth_layer_support w ht hb g u hh).2
  simp only [smoothLayer,H,lintegral_zero]

theorem smoothLayer_integral (g : Layers (F.dims w)) (T : ℝ) :
    (∫⁻ h,F.smoothLayer w T (liftedLayers (F.activeIndices w) g h)
      ∂Measure.pi (fun i => canonicalAdelicHaar (F.activeField w i) (length w i))) =
      ∫⁻ h in Inv.inv ⁻¹' Set.pi Set.univ
        (fun i => adelicPrincipalDomain (F.activeField w i) (length w i)),
        F.smoothMass w T (liftedRational (F.activeIndices w))
          (liftedLayers (F.activeIndices w) g h)
          ∂Measure.pi (fun i => canonicalAdelicHaar (F.activeField w i) (length w i)) :=
  coupled_layers (F.activeIndices w) g (F.smooth_measurable w T)

theorem type_orbital (hn : 0 < n) (ht : 0 < T) (a : F.Inputs w T)
    (hb : ∀ a : F.Inputs w T,BoundedWindow (F.dims w) n D (inputGL a)) {C : ℝ≥0∞}
    (hc : ∀ g : Layers (F.dims w),
      (∀ i,Representative (orderIndex (F.p (primary w i))) (g i)) →
      (∫⁻ h in Inv.inv ⁻¹' Set.pi Set.univ
        (fun i => adelicPrincipalDomain (F.activeField w i) (length w i)),
        F.smoothMass w T (liftedRational (F.activeIndices w))
          (liftedLayers (F.activeIndices w) g h)
          ∂Measure.pi (fun i => canonicalAdelicHaar (F.activeField w i) (length w i))) ≤
        (∏ i,adelicSqrtDiscr (F.activeField w i)^((length w i)^2))*C) :
    (typeCount F w T : ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤
      qrSphereMass n * ((∏ i,cost n (F.p (primary w i)).natDegree *
        ENNReal.ofReal (testRadius n T)^((length w i)^2*(F.p (primary w i)).natDegree.choose 2) *
          ((orderIndex (F.p (primary w i))).divisors.card:ℝ≥0∞)^localExponent n)*C) := by
  refine (F.smooth_lower w T).trans (mul_le_mul_right ?_ _)
  have hd (i) : F.dims w i ≤ n :=
    (Finset.single_le_sum (f:=F.dims w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (inputs_size a)
  have hp : 0 < testRadius n T := by unfold testRadius; positivity
  apply product_layer_orbital (fun i => F.p (primary w i)) (F.dims w) (length w)
    (fun i => F.monic _) (fun i => F.integral _) (F.activeIndices w) (length_pos w)
    (F.standardBlock w) (fun i => standardRoot_apply (F.monic _) _) hd hp (f := F.smoothLayer w T)
    (F.smooth_measurable w T).lintegral_prod_right' (F.smoothLayer_test w ht.le hb)
  intro g hg
  exact (F.smoothLayer_integral w g T).trans_le (hc g hg)

end
end Matrices.Prescribed.Factors
