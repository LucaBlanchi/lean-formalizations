module

public import Matrices.PrescribedTypeOrbital
public import Matrices.PrescribedLayerCommute

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix Polynomial LocalOrder
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3500000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {T D R : ℝ}

local instance irredRoot (i : Fin r) : Fact (Irreducible (F.p i)) := ⟨F.irred _⟩

def offIntegral (L : ℝ) (g : Layers (F.dims w)) :=
    adelicJac (F.dims w) g *
      (∫⁻ u in adelicUnipotentCell ℚ (F.dims w), ∑' M : F.AllowedMatrix w, F.offWeight w L g u M.val
          ∂adelicUnipotentHaar ℚ (F.dims w))

theorem smoothMass_off (ht : 0 ≤ T) (a : F.Inputs w T)
    (g : Layers (F.dims w)) :
    F.smoothMass w T (liftedRational (F.activeIndices w)) g ≤
      (overlapCost n : ℝ≥0∞) * F.offIntegral w (testRadius n T) g := by
  unfold offIntegral
  rw [← lintegral_const_mul' _ _ (adelicJac_finite _ _),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_mono
  intro u
  rw [F.smoothSum_eq]
  exact F.moved_majorant w ht a _ (liftedRational_injective _) (F.liftedRational_commutes w) g u

theorem type_from_chain (hn : 0 < n) (ht : 0 < T) (a : F.Inputs w T)
    (hb : ∀ a : F.Inputs w T,BoundedWindow (F.dims w) n D (inputGL a)) {C : ℝ≥0∞}
    (hband : ∀ g : Layers (F.dims w),
      (∀ i,Representative (orderIndex (F.p (primary w i))) (g i)) →
      ∀ x,Bands (F.dims w) D (liftedLayers (F.activeIndices w) g x) →
      x ∈ Inv.inv ⁻¹' Set.pi Set.univ (fun i => adelicPrincipalDomain (F.activeField w i) (length w i)) →
        ∀ i,x i ∈ chainBand (F.activeField w i) (length w i) R (testRadius n T))
    (hoff : ∀ g : Layers (F.dims w),
      (∀ i,LayerTest (F.standardBlock w i) (testRadius n T) (g i)) →
      (∀ i,Representative (orderIndex (F.p (primary w i))) (g i)) →
      (∫⁻ h in Set.pi Set.univ
        (fun i => chainBand (F.activeField w i) (length w i) R (testRadius n T)),
        F.offIntegral w (testRadius n T) (liftedLayers (F.activeIndices w) g h)
          ∂Measure.pi (fun i => canonicalAdelicHaar (F.activeField w i) (length w i))) ≤
        C * (∏ i,adelicSqrtDiscr (F.activeField w i)^((length w i)^2))) :
    (typeCount F w T : ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤
      qrSphereMass n * ((∏ i,cost n (F.p (primary w i)).natDegree *
        ENNReal.ofReal (testRadius n T)^((length w i)^2*(F.p (primary w i)).natDegree.choose 2) *
          ((orderIndex (F.p (primary w i))).divisors.card:ℝ≥0∞)^localExponent n)*((overlapCost n:ℝ≥0∞)*C)) := by
  apply F.type_orbital w hn ht a hb
  intro g hg
  have hx (x) (h : F.smoothMass w T (liftedRational (F.activeIndices w))
      (liftedLayers (F.activeIndices w) g x) ≠ 0) :=
    F.smoothMass_support w ht.le hb _ (F.liftedRational_commutes w) _ h
  by_cases htest : ∀ i,LayerTest (F.standardBlock w i) (testRadius n T) (g i)
  · rw [mul_comm _ ((overlapCost n:ℝ≥0∞)*C),mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (hoff g htest hg) _)
    have h₁ := (MeasurableSet.univ_pi
      (fun i => adelicPrincipalDomain_measurable (F.activeField w i) (length w i))).preimage
      measurable_inv
    have h₂ := MeasurableSet.univ_pi
      (fun i => chainBand_measurable (F.activeField w i) (length w i) R (testRadius n T))
    rw [← lintegral_indicator h₁,← lintegral_indicator h₂,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    apply lintegral_mono
    intro x
    by_cases hz : x ∈ Inv.inv ⁻¹' Set.pi Set.univ
        (fun i => adelicPrincipalDomain (F.activeField w i) (length w i))
    · rw [Set.indicator_of_mem hz]
      by_cases hh : F.smoothMass w T (liftedRational (F.activeIndices w))
          (liftedLayers (F.activeIndices w) g x) = 0
      · rw [hh];exact zero_le
      have hy : x ∈ Set.pi Set.univ
          (fun i => chainBand (F.activeField w i) (length w i) R (testRadius n T)) :=
        fun i _ => hband g hg x (hx x hh).1 hz i
      simp only [Set.indicator_of_mem hy]
      exact F.smoothMass_off w ht.le a _
    rw [Set.indicator_of_notMem hz]
    exact zero_le
  have he (x) : F.smoothMass w T (liftedRational (F.activeIndices w))
      (liftedLayers (F.activeIndices w) g x) = 0 := by
    by_contra hh
    apply htest
    intro i
    exact layerTest_back (F.activeIndices w i) (x i) _ (AdjoinRoot.root (F.p (primary w i)))
      (standardRoot_apply (F.monic _) _) ((hx x hh).2 i)
  simp only [he,lintegral_zero,zero_le]

end
end Matrices.Prescribed.Factors
