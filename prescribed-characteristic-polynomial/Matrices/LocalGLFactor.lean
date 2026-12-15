module

public import Matrices.EulerCutoffLog

@[expose] public section

namespace Matrices
open Finset Real
noncomputable section

def localGLMass (q a : ℕ) : ℝ :=
  ∏ i : Fin a, (1-((q:ℝ)^(i.val+1))⁻¹)

def localGLFactor (q a : ℕ) : ℝ := (localGLMass q a)⁻¹

 theorem localGLMass_pos {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : 0 < localGLMass q a := by
  have hqr : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  unfold localGLMass
  apply prod_pos
  intro i _
  have hp : (1:ℝ) < (q:ℝ)^(i.val+1) := one_lt_pow₀ hqr (by omega)
  exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hp)

 theorem localGLFactor_le {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    localGLFactor q a ≤ ((1-(q:ℝ)⁻¹)⁻¹)^a := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : 0 < (q:ℝ) := by linarith
  have hb : 0 < 1-(q:ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ hq0).mpr (by linarith))
  have hprod : (1-(q:ℝ)⁻¹)^a ≤ localGLMass q a := by
    have he : (∏ _i : Fin a, (1-(q:ℝ)⁻¹)) = (1-(q:ℝ)⁻¹)^a := by simp
    rw [← he]
    unfold localGLMass
    apply prod_le_prod₀ (fun _ _ => hb.le)
    intro i _
    apply sub_le_sub_left
    apply inv_anti₀ hq0
    calc
      (q:ℝ) = (q:ℝ)*1 := (mul_one _).symm
      _ ≤ (q:ℝ)*(q:ℝ)^i.val := mul_le_mul_of_nonneg_left (one_le_pow₀ hq1) hq0.le
      _ = (q:ℝ)^(i.val+1) := by rw [pow_succ]; ring
  exact (inv_anti₀ (pow_pos hb a) hprod).trans_eq (inv_pow ..).symm

 theorem localGLFactor_prime_le {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (a : ℕ) :
    localGLFactor q a ≤ ((1-(p:ℝ)⁻¹)⁻¹)^a := by
  refine (localGLFactor_le (hp.trans hpq) a).trans ?_
  apply pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
    (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega)))))
  apply inv_anti₀ (sub_pos.mpr ((inv_lt_one₀ (by positivity : 0 < (p:ℝ))).mpr
    (show (1:ℝ) < p by exact_mod_cast (show 1 < p by omega))))
  exact sub_le_sub_left (inv_anti₀ (by positivity : 0 < (p:ℝ)) (by exact_mod_cast hpq)) 1

end
end Matrices
