module

public import Proofs.Frames
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {F : Matrix κ ι ℂ} {γ p : ℝ}

theorem Tight.diff (hf : Tight γ F) (p : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ‖moment γ p F r - jacobi γ p r 0‖ =
    ‖centered p (gram γ F) r - ((Fintype.card ι:ℂ)*γ) * jacobi γ p r 0‖ / Fintype.card κ := by
  have hn : (Fintype.card κ:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hf.trace _ _ hr,hf.aspect,←Complex.norm_natCast,←norm_div,sub_div,
    mul_div_cancel_left₀ _ hn]

theorem Tight.scale (hf : Tight γ F) (hg : 0 ≤ γ) (p : ℝ) :
    err p (off γ (gram γ F)) / Fintype.card κ = (p*(1-p))^2*γ^3*coherence F := by
  have hn : (Fintype.card κ:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (Fintype.card ι:ℝ)*γ = Fintype.card κ := by exact_mod_cast hf.aspect
  rw [err,hf.offEnergy hg,div_eq_iff hn,←h]
  ring

theorem Tight.bound (hf : Tight γ F) (hg : Density γ) (hp : Density p) (r : ℕ) (hr : 1 ≤ r) :
    ‖moment γ p F r - jacobi γ p r 0‖ ≤ 102^r*(p*(1-p))^2*γ^3*coherence F := by
  rw [hf.diff p r hr]
  refine (div_le_div_of_nonneg_right (projected_bound hf.flat hg hp r hr) (by positivity)).trans ?_
  rw [mul_div_assoc,←err]
  rw [hf.scale hg.1]
  exact le_of_eq (by ring)

theorem Tight.sharp (hf : Tight γ F) (hg : 0 ≤ γ) (p : ℝ) :
    ‖moment γ p F 4 - jacobi γ p 4 0‖ = (p*(1-p))^2*γ^3*coherence F := by
  rw [hf.diff p 4 (by norm_num),fourth_exact hf.flat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (err_pos _ _),hf.scale hg]

end ManovaMoments
