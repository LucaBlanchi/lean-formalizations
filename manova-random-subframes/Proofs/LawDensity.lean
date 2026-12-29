module

public import Proofs.LawSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real Set MeasureTheory PowerSeries

variable {γ p z ρ e : ℝ} {f g : ℝ → ℝ}
def nuLaw (γ p : ℝ) (f : ℝ → ℝ) := (1-p/γ)*f 0 + (p/γ)*sigmaLaw γ p f

namespace Interior
variable (h : Interior γ p)
include h

theorem nu_add (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    nuLaw γ p (fun x => f x+g x) = nuLaw γ p f + nuLaw γ p g := by
  simp only [nuLaw,h.sigma_add hf hg];ring

omit h in
theorem nu_mul (γ p c : ℝ) (f : ℝ → ℝ) :
    nuLaw γ p (fun x => c*f x) = c*nuLaw γ p f := by
  rw [nuLaw,nuLaw,sigma_mul];ring

theorem nu_uncenter (n k : ℕ) :
    uncenter p (fun j => (nuLaw γ p (fun x => (x-p)^(j+k)):ℂ)) n =
    (nuLaw γ p (fun x => x^n * (x-p)^k):ℂ) := by
  induction n generalizing k with
  | zero => simp [uncenter_zero]
  | succ n ih =>
    rw [uncenter_succ,ih,show (fun j => (nuLaw γ p (fun x => (x-p)^(j+1+k)):ℂ)) =
      (fun j => (nuLaw γ p (fun x => (x-p)^(j+(k+1))):ℂ)) by simp [Nat.add_assoc,Nat.add_comm 1],
      ih,←Complex.ofReal_mul,←Complex.ofReal_add,←nu_mul,←h.nu_add
        (f:=fun x => x^n*(x-p)^(k+1)) (g:=fun x => p*(x^n*(x-p)^k)) (by fun_prop) (by fun_prop)]
    congr 2;funext x;ring

theorem nu_w :
    C (γ:ℂ) * (PowerSeries.mk (uncenter p
      (fun j => (nuLaw γ p (fun x => (x-p)^j):ℂ))) - 1) =
    C (p:ℂ) * (PowerSeries.mk (fun n => (sigmaLaw γ p (fun x => x^n):ℂ)) - 1) := by
  have hg : (γ:ℂ) ≠ 0 := by exact_mod_cast h.hg.ne'
  apply PowerSeries.ext
  intro n
  have he := h.nu_uncenter n 0
  simp only [Nat.add_zero,pow_zero,mul_one] at he
  rw [coeff_C_mul,coeff_C_mul,map_sub,map_sub,coeff_mk,coeff_mk,he]
  cases n with
  | zero => simp [nuLaw,h.sigma_one]
  | succ n => simp [nuLaw];field_simp

theorem nu_is_manova :
    IsMANOVA γ p (fun j => (nuLaw γ p (fun x => (x-p)^j):ℂ)) := by
  simp only [IsMANOVA,h.nu_w]
  refine ⟨?_,h.sigma_quad⟩
  simp [h.sigma_one]

end Interior
end ManovaMoments
