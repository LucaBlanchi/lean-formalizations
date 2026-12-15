module

public import Matrices.PrescribedWindowShift
public import Matrices.PrescribedBlockSplit

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

theorem window_mass_lower (η : GL (BlockIndex m) ℚ) :
    blockSphere m * windowMass (∑ i,m i) ≤
      qrSphereMass (∑ i,m i) * windowMassAt m η⁻¹ := by
  obtain ⟨γ,d,u,he⟩ := ambient_split m η
  rw [he,_root_.mul_inv_rev,_root_.mul_inv_rev,← map_inv,← map_inv,mul_assoc]
  have hi : windowMassAt m (u.val⁻¹ * (blockGL m d⁻¹ *
      GeneralLinearGroup.map (Int.castRingHom ℚ) γ⁻¹)) =
      windowMassAt m (GeneralLinearGroup.map (Int.castRingHom ℚ) γ⁻¹) :=
    (windowMassAt_upper m _ u⁻¹).trans (windowMassAt_diag m _ d⁻¹)
  rw [hi]
  exact integral_windowAt m γ⁻¹

end
end Matrices.Prescribed
