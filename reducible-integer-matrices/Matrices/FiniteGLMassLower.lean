module

public import Matrices.FiniteGeneralLinearSet
public import Matrices.LocalGLFactor

@[expose] public section

namespace Matrices
open Matrix Finset Real
noncomputable section

 theorem finiteGLSet_card_lower (E : Type*) [Field E] [Fintype E] (n : ℕ) :
    ((Fintype.card E:ℝ)^n)^n * (1-(Fintype.card E:ℝ)⁻¹)^n ≤ (finiteGLSet E n).card := by
  let q := Fintype.card E
  have hq : (2:ℕ) ≤ q := Fintype.one_lt_card
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hf (i : Fin n) : (q:ℝ)^n*(1-(q:ℝ)⁻¹) ≤ ((q^n-q^i.val : ℕ):ℝ) := by
    have hi : (q:ℝ)^i.val*(q:ℝ) ≤ (q:ℝ)^n := by
      rw [←pow_succ]
      exact pow_le_pow_right₀ hq1 i.isLt
    have hi' : (q:ℝ)^i.val ≤ (q:ℝ)^n/(q:ℝ) := (le_div_iff₀ hq0).mpr hi
    have hn : q^i.val ≤ q^n := by
      exact_mod_cast (pow_le_pow_right₀ hq1 i.isLt.le)
    rw [Nat.cast_sub hn,Nat.cast_pow,Nat.cast_pow]
    rw [div_eq_mul_inv] at hi'
    nlinarith
  calc
    _ = ∏ _i : Fin n, ((q:ℝ)^n*(1-(q:ℝ)⁻¹)) := by simp [mul_pow,q]
    _ ≤ ∏ i : Fin n, ((q^n-q^i.val : ℕ):ℝ) := prod_le_prod₀
      (fun _ _ => mul_nonneg (pow_nonneg hq0.le _) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)))
      (fun i _ => hf i)
    _ = (finiteGLSet E n).card := by rw [finiteGLSet_card,Nat.cast_prod]

end
end Matrices
