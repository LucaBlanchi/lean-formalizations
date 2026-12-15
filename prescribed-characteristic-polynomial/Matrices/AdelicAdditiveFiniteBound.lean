module

public import Matrices.AdelicAdditiveFiniteScalar

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory IsDedekindDomain
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ}

theorem finiteVolume_upper (g : FiniteAdelicGL ℚ n) {m : ℕ} (hm : m ≠ 0)
    (h : ∀ i j, m • g.val i j ∈ finInt ℚ) : finiteVolume g ≤ (m : ℝ≥0∞) ^ n := by
  let M := (m : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
  have he : M.det = (m : ℚ)^n := by simp [M]
  let d : GL (Fin n) ℚ := GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr (he.trans_ne (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm))))
  have ht : (m : ℝ≥0∞)^n * finiteVolume (principalFinite d) = 1 := by
    have hh := finiteVolume_principal d
    rw [show d.val.det = (m:ℚ)^n from he,map_pow,map_natCast,
      abs_of_nonneg (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast] at hh
    exact hh
  have ha : (principalFinite d).val = (m : FinRing ℚ) • (1 : Matrix (Fin n) (Fin n) (FinRing ℚ)) := by
    change M.map (algebraMap ℚ (FinRing ℚ)) = _
    ext i j : 1
    by_cases h : i = j <;> simp [M,h]
  have hb : ∀ i j, (principalFinite d * g).val i j ∈ finInt ℚ := by
    intro i j
    rw [Units.val_mul,ha,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply,smul_eq_mul]
    simpa only [nsmul_eq_mul] using h i j
  calc
    _ = (m : ℝ≥0∞)^n * finiteVolume (principalFinite d * g) := by
      rw [finiteVolume_mul,← mul_assoc,ht,one_mul]
    _ ≤ _ := mul_le_of_le_one_right (zero_le) (finiteVolume_upper_integral _ hb)

end
end Matrices.Prescribed
