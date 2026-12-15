module

public import Matrices.PrescribedParContinuous

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

def windowAt (η : GL (BlockIndex m) ℚ) (g : Layers m) (u : blockUnipotent m RatA) :=
  adelicJac m g * Set.indicator {z : Ambient (BlockIndex m) | smallAmbient (∑ i,m i) z}
    (fun _ => (1 : ℝ≥0∞)) (parAmbient m g u * ambientPrincipal _ η)

theorem measurable_windowAt (η : GL (BlockIndex m) ℚ) :
    Measurable (Function.uncurry (windowAt m η)) := by
  let f := fun z : Layers m × blockUnipotent m RatA =>
    parAmbient m z.1 z.2 * ambientPrincipal _ η
  have hc : Continuous f := (parAmbient_continuous m).mul continuous_const
  have h := smallAmbient_measurable hc (∑ i,m i)
  apply (adelicJac_measurable m |>.comp measurable_fst).mul
  exact measurable_const.indicator h

theorem integral_windowAt (γ : GL (BlockIndex m) ℤ) :
    blockSphere m * windowMass (∑ i,m i) ≤
      qrSphereMass (∑ i,m i) * ∫⁻ g,∫⁻ u,
        windowAt m (GeneralLinearGroup.map (Int.castRingHom ℚ) γ) g u
          ∂rationalUHaar m ∂layersHaar m := by
  let η := GeneralLinearGroup.map (Int.castRingHom ℚ) γ
  let q := ambientPrincipal _ η
  refine adelic_window m q.1 (measurable_windowAt m η) ?_
  intro g d hd X y hy
  rw [windowAt,adelicJac_integral m g d hd]
  apply mul_le_mul_right
  let P := parAmbient m (layersJoin m (g,d)) (uJoin m (X,y))
  have hi := parAmbient_integral m g d hd X y hy
  have hv : IntegralEntries q.2.val := by
    intro i j
    change algebraMap ℚ (FinRing ℚ) (γ.val i j) ∈ finInt ℚ
    rw [map_intCast]
    exact ⟨γ.val i j,map_intCast _ _⟩
  have hw : IntegralEntries q.2.inv := by
    intro i j
    change algebraMap ℚ (FinRing ℚ) (γ.inv i j) ∈ finInt ℚ
    rw [map_intCast]
    exact ⟨γ.inv i j,map_intCast _ _⟩
  by_cases hb : (parPoint m (diagVal m g) X * q.1.val) ∈ window ((∑ i,m i : ℕ)+1 : ℝ)
  · have hh : smallAmbient (∑ i,m i) (P*q) := by
      refine ⟨?_,hi.1.mul hv,hw.mul hi.2⟩
      change P.1.val * q.1.val ∈ _
      rw [show P.1.val = _ from parAmbient_arch m g d X y]
      exact hb
    rw [windowTest,Set.indicator_of_mem hb,Set.indicator_of_mem (show P*q ∈ {z | smallAmbient (∑ i,m i) z} from hh)]
  rw [windowTest,Set.indicator_of_notMem hb]
  exact zero_le

end
end Matrices.Prescribed
