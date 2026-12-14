module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Filter
open scoped Classical Topology

/-- Robbins' stepwise estimate and the proved Stirling limit give a
finite remainder bound, rather than only an asymptotic equivalence. -/
theorem log_stirling_sequence_error {n : ℕ} (hn : 0<n) :
    0≤Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) ∧
      Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi)≤1/(12*(n:ℝ)) := by
  let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (k+1))-1/(12*((k+1:ℕ):ℝ))
  have hmono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    have hs := Stirling.log_stirlingSeq_sdiff_le (k+1)
    simp only [Nat.cast_add,Nat.cast_one] at hs
    have he : 1/(12*((k:ℝ)+1)*((k:ℝ)+1+1))=
        1/(12*((k:ℝ)+1))-1/(12*((k:ℝ)+1+1)) := by field_simp <;> ring
    rw [he] at hs
    dsimp [f]
    simp only [Nat.cast_add,Nat.cast_one]
    linarith
  have hlog : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k+1))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity : Real.sqrt Real.pi≠0)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have htop : Tendsto (fun k : ℕ => 12*((k+1:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop' (by norm_num)
  have hsmall : Tendsto (fun k : ℕ => 1/(12*((k+1:ℕ):ℝ))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop htop
  have hlim : Tendsto f atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    simpa only [sub_zero] using hlog.sub hsmall
  have hlow : Real.log (Real.sqrt Real.pi)≤Real.log (Stirling.stirlingSeq n) :=
    Real.log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  constructor
  · linarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have hh := hmono.ge_of_tendsto hlim k
    dsimp [f] at hh
    linarith

noncomputable def logStirlingRemainder (n : ℕ) : ℝ :=
  Real.log (n.factorial:ℝ)-
    ((n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+Real.log (n:ℝ)/2+Real.log (2*Real.pi)/2)

theorem logStirlingRemainder_eq {n : ℕ} (hn : 0<n) :
    logStirlingRemainder n=Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula]
  rw [Real.log_div hnR.ne' (Real.exp_pos 1).ne',Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hnR.ne',Real.log_sqrt Real.pi_pos.le]
  dsimp [logStirlingRemainder]
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
  ring

/-- The fully quantified logarithmic Stirling estimate for every n>=1. -/
theorem logStirlingRemainder_bounds {n : ℕ} (hn : 0<n) :
    0≤logStirlingRemainder n ∧ logStirlingRemainder n≤1/(12*(n:ℝ)) := by
  rw [logStirlingRemainder_eq hn]
  exact log_stirling_sequence_error hn

#print axioms logStirlingRemainder_bounds
end AiMath.Littlewood
