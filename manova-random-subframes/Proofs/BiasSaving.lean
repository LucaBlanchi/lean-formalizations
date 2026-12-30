module

public import Proofs.BiasBilinear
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

variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} [NeZero j] {f : Fin j → V}

theorem Scenario.phase_norm (u : Scenario a) :
    ‖u.Q‖ / (u.n:ℝ) ≤ a⁻¹ * u.L⁻¹ := by
  have ha := u.box.positive
  have hl := u.L_pos
  have hn : 0 < (u.n:ℝ) := zero_lt_one.trans u.frame.large
  have he : a ≤ Real.sqrt (u.γ*(1-u.γ)) := by
    exact (Real.sqrt_sq ha.le).symm.trans_le (Real.sqrt_le_sqrt (show a^2 ≤ u.γ*(1-u.γ) by
      rw [sq];exact mul_le_mul u.box.gle u.box.gc' ha.le u.box.g.le))
  have hc : ‖u.Q‖ ≤ (amplitude u.n u.γ)⁻¹ := by
    rw [Scenario.Q,phase,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos u.frame.amp]
    exact mul_le_of_le_one_right (inv_nonneg.mpr u.frame.amp.le)
      (off_bound u.frame.flat ⟨u.box.g.le,u.box.gc.le⟩)
  have hd : (amplitude u.n u.γ)⁻¹ ≤ u.L/a := by
    rw [amplitude,Real.sqrt_div (mul_pos u.box.g (sub_pos.mpr u.box.gc)).le,inv_div]
    exact div_le_div_of_nonneg_left hl.le ha he
  refine (div_le_div_of_nonneg_right (hc.trans hd) hn.le).trans ?_
  field_simp
  linarith [u.L_sq]

theorem total_saving (u : Scenario a) (hp : proper f) (i : Fin j) (hi : ¬repeated f i) :
    ‖totalPhase u f‖ ≤ (u.n:ℝ)^Fintype.card V * (a⁻¹ * u.L⁻¹) := by
  have hn : 0 < (u.n:ℝ) := zero_lt_one.trans u.frame.large
  apply le_trans _ (mul_le_mul_of_nonneg_left u.phase_norm (by positivity : 0 ≤ (u.n:ℝ)^Fintype.card V))
  let g (w : V → u.I) := edges u.Q (w ∘ f)
  have hb (w : V → u.I) :
      ‖∑ x, ∑ y, g (update (update w (f i) x) (f (i+1)) y)‖ ≤ (u.n:ℝ)*‖u.Q‖ := by
    obtain ⟨r,s,hr,hs,hh⟩ := split_edges hp i hi u.Q u.phases w
    simp_rw [g,hh]
    exact bilinear _ _ _ hr hs
  have hh := (norm_sum_le ..).trans (sum_le_sum (s:=univ) (fun w _ => hb w))
  rw [update_pair_sum,norm_mul,norm_pow,Complex.norm_natCast,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fun,Nat.cast_pow] at hh
  change (u.n:ℝ)^2 * ‖totalPhase u f‖ ≤ (u.n:ℝ)^Fintype.card V * ((u.n:ℝ)*‖u.Q‖) at hh
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  exact hh.trans_eq (by field_simp)

theorem unique_edge (a : ℝ) (hp : proper f) (i : Fin j) (hi : ¬repeated f i) :
    Tendsto (fun u : Scenario a => normalizedPhase u f) (limit a) (𝓝 0) := by
  apply Near.zero.mp
  apply (approx_total a f).trans
  apply Near.zero.mpr
  have hh := (powers_limit a (Fintype.card V)).mul
    (((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (shift_limit a 1))).const_mul a⁻¹))
  rw [mul_zero,mul_zero] at hh
  refine squeeze_zero_norm (fun u => ?_) hh
  dsimp only [Function.comp_apply]
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.L_pos,pow_mul,u.L_sq,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (total_saving u hp i hi) (pow_nonneg (sub_pos.mpr u.frame.large).le _)


end Bias

end ManovaMoments
