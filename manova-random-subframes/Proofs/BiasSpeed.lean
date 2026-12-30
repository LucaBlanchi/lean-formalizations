module

public import Proofs.BiasCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def elasticity (γ p t : ℝ) := (1-weight γ p t)/(left γ p t*right γ p t)
def lawAlong (γ p t : ℝ) := logLaw γ p (success γ p t)

namespace Interior
variable (h : Interior γ p t)
include h

theorem elasticity_ge : 1 ≤ elasticity γ p t := by
  have hd : left γ p t ≤ 1 :=
    sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.gc.le) h.prob.le) h.pos.le)
  have he : right γ p t ≤ 1 :=
    sub_le_self _ (mul_nonneg (mul_nonneg h.g.le (sub_nonneg.mpr h.q.le)) h.pos.le)
  rw [elasticity,weight_factor,le_div_iff₀ (mul_pos h.l h.r)]
  nlinarith [mul_le_of_le_one_left h.r.le hd,mul_le_of_le_one_right h.l.le he]

theorem snr_slope :
    HasDerivAt (snr γ p) (snr γ p t * elasticity γ p t / t) t := by
  have ht := h.pos
  have hl := h.l
  have hr := h.r
  have hd : HasDerivAt (left γ p) (-((1-γ)*p)) t := by
    simpa [left] using! ((hasDerivAt_id' t).const_mul ((1-γ)*p)).const_sub 1
  have he : HasDerivAt (right γ p) (-(γ*(1-p))) t := by
    simpa [right] using! ((hasDerivAt_id' t).const_mul (γ*(1-p))).const_sub 1
  convert! ((hasDerivAt_id' t).const_mul γ).div (hd.mul he) (mul_pos hl hr).ne' using 1
  simp only [snr,elasticity,Pi.mul_apply]
  field_simp
  unfold left right weight
  ring

theorem law_slope :
    HasDerivAt (lawAlong γ p) (success γ p t * elasticity γ p t / t) t := by
  have ht := h.pos
  have hl := h.l
  have hr := h.r
  have hc := h.gamma_pos
  have hy : HasDerivAt (success γ p) (γ/(1+γ*p*t)^2) t := by
    convert! ((hasDerivAt_id' t).const_mul γ).div
      (((hasDerivAt_id' t).const_mul (γ*p)).const_add 1) hc.ne' using 1
    ring
  obtain ⟨h1,h2,h3⟩ := h.factors
  have ha := (log_deriv h.g h.prob h.law.2.1 (h2.symm ▸ div_pos hl hc)
    (h1.symm ▸ div_pos one_pos hc)).comp t hy
  convert! ha using 1
  rw [logSlope,h1,h2,h3,elasticity,weight_factor,success]
  field_simp
  ring
end Interior


end Bias

end ManovaMoments
