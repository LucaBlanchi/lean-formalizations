module

public import Proofs.GaugeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choosing fixed constants before taking the large-word limit. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers Filter Topology Clock
open scoped Classical
variable {D C P Q M β G e k t : ℝ}

theorem choose_scale (hM : 0 < M) (H : ℝ) :
    ∃ β : ℝ,0 < β ∧ β ≤ 1 ∧ M*β^2 ≤ 1 ∧ 2*(M*β^2)^2*Real.exp H ≤ β^3/8 := by
  let c := 1+M+16*M^2*Real.exp H
  have hc : 0 < c := by unfold c;positivity
  have h₁ : 1 ≤ c := by unfold c; linarith [show 0 ≤ M^2*Real.exp H by positivity]
  have h₂ : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  refine ⟨c⁻¹,by positivity,h₂,?_,?_⟩
  · have hm : M*c⁻¹ ≤ 1 := by
      rw [←div_eq_mul_inv,div_le_one hc]
      unfold c;linarith [show 0 ≤ M^2*Real.exp H by positivity]
    rw [sq,←mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hm).trans h₂
  field_simp
  unfold c;linarith

theorem exp_gain (hp : 0 < β) (hb : β ≤ 1) : Real.exp (-(β^3)) ≤ 1-β^3/2 := by
  rw [Real.exp_neg,←one_div,div_le_iff₀ (by positivity)]
  have he : β^3 ≤ 1 := pow_le_one₀ hp.le hb
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β^3)) (by linarith : 0 ≤ 1-β^3/2)
  nlinarith only [hh,mul_nonneg (pow_nonneg hp.le 3) (sub_nonneg.mpr he)]

theorem scales (hC : 1 ≤ C) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hm : M*G=2+(D+1)*C)
    (ht : t*e ≤ D*k*e+β^2) (ht' : t ≤ (D+1)*k)
    (he : 0 < e) (hk : k*e^3=1) :
    t*(β*e+C*(β*e)^3)-k*(D*(β*e)+M*G*(β*e)^3) ≤ -(β^3) ∧
    t*(P*(M*β^2*e^2)^2) ≤ (D+1)*P*(M*β^2)^2*e ∧
    t*(e+Q*e^3)-k*(D*e) ≤ 1+Q*(D+1) := by
  have h₁ : t*e^3 ≤ D+1 := by
    have hu := mul_le_mul_of_nonneg_right ht' (pow_nonneg he.le 3)
    rwa [mul_assoc,hk,mul_one] at hu
  have h₂ := pow_le_one₀ hβ.le hβ' (n:=2)
  have hc : 0 ≤ C := by linarith
  have hp : 0 ≤ P := by linarith
  have hq : 0 ≤ Q := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [hm]
    linarith only [mul_le_mul_of_nonneg_right ht hβ.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ C*β^3 by positivity),
      congrArg (fun u => u*(2+(D+1)*C)*β^3) hk]
  · linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ P*(M*β^2)^2*e by positivity)]
  linarith only [ht,h₂,mul_le_mul_of_nonneg_right h₁ hq]

def scale (k : ℕ) := (third k)⁻¹

theorem scale_top : Tendsto scale atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp third_top

theorem budget_scale {k t : ℕ} (hk : 0 < k) (hβ : 0 < β) (hβ' : β ≤ 1)
    (ht : (t:ℝ) ≤ D*k+β^2*third k) :
    t*scale k ≤ D*k*scale k+β^2 ∧ (t:ℝ) ≤ (D+1)*k ∧
    0 < scale k ∧ (k:ℝ)*scale k^3 = 1 := by
  have hh := third_ge hk
  have hp : 0 < third k := by linarith
  have he : third k * scale k = 1 := mul_inv_cancel₀ hp.ne'
  have hu : 0 < scale k := by unfold scale;positivity
  have h₁ : third k ≤ k := by
    rw [←third_cube k];exact le_self_pow₀ hh (by decide : 3 ≠ 0)
  refine ⟨?_,?_,hu,?_⟩
  · exact (mul_le_mul_of_nonneg_right ht hu.le).trans (by rw [add_mul,mul_assoc (β^2),he,mul_one])
  · have hl := mul_le_of_le_one_left hp.le (pow_le_one₀ hβ.le hβ' (n:=2))
    linarith
  rw [←third_cube k,←mul_pow,he,one_pow]

end DirectProduct.Bend
