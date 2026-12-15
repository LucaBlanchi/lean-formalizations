module

public import Matrices.AdelicAdditiveOffsets
public import Matrices.PrescribedStandardZero

@[expose] public section

namespace Matrices.Prescribed.Factors
open Matrix Polynomial
noncomputable section

variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {s t j l : Fin (countActive w)}

theorem standard_sylvester_surjective (h : primary w s ≠ primary w t) :
    Function.Surjective (sylvester (F.standardBlock w s) (F.standardBlock w t)) := by
  apply LinearMap.injective_iff_surjective.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  have he : X * F.standardBlock w t = F.standardBlock w s * X := sub_eq_zero.mp hx
  obtain ⟨p,q,hpq⟩ := F.coprime h
  have hB := congrArg (aeval (F.standardBlock w s)) hpq
  rw [map_add,map_mul,map_mul,F.standardBlock_zero,mul_zero,zero_add,map_one] at hB
  have hC := intertwine_aeval he (F.p (primary w t))
  rw [F.standardBlock_zero,Matrix.mul_zero] at hC
  calc
    X = (1 : Matrix (Fin (F.dims w s)) (Fin (F.dims w s)) ℚ) * X := (Matrix.one_mul X).symm
    _ = 0 := by rw [← hB,Matrix.mul_assoc,← hC, Matrix.mul_zero]

theorem standard_offset (hsj : s < j) (hjl : j < l) (t : Fin (countActive w))
    (Y : Matrix (Fin (F.dims w s)) (Fin (F.dims w t)) ℚ)
    (Z : Matrix (Fin (F.dims w j)) (Fin (F.dims w l)) ℚ)
    (hz : primary w j = primary w l →
      Z * F.standardBlock w l = F.standardBlock w j * Z ∧ Function.Injective Z.mulVec) :
    OffsetStep (F.standardBlock w s) (F.standardBlock w t) (F.standardBlock w j)
      (F.standardBlock w l) Y Z := by
  by_cases h : primary w s = primary w l
  · have h₁ : primary w s ≤ primary w j := ((active_lt w s j).mp hsj).elim
      (fun he => he.le) (fun he => he.1.le)
    have h₂ : primary w j ≤ primary w l := ((active_lt w j l).mp hjl).elim
      (fun he => he.le) (fun he => he.1.le)
    have he : primary w j = primary w l := le_antisymm h₂ (h ▸ h₁)
    obtain ⟨hc,hi⟩ := hz he
    have hB : aeval (F.standardBlock w s) (F.p (primary w l)) = 0 := by
      rw [← h]; exact F.standardBlock_zero _ _
    have hC : aeval (F.standardBlock w j) (F.p (primary w l)) = 0 := by
      rw [← he]; exact F.standardBlock_zero _ _
    apply offsetStep_primary _ _ _ _ _ _ (F.irred (primary w l)).separable hB hC (F.standardBlock_zero w l)
    rw [projection_characterization _ _ _ hc (by rw [sub_self]; exact Submodule.zero_mem _)]
    exact hi
  · exact offsetStep_surjective _ _ _ _ _ _ (F.standard_sylvester_surjective w h)

end
end Matrices.Prescribed.Factors
