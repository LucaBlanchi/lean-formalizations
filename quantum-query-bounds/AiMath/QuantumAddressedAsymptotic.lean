module

public import AiMath.QuantumQueryTheorem2Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def addressedLogTail (n q : ℕ) : ℝ := -Real.log (missingFraction n q)
noncomputable def addressedInclusion (L : ℝ) : ℝ := 100*Real.log L/L
noncomputable def addressedAddressBits (n : ℕ) : ℕ := ⌈9*Real.log (n:ℝ)/Real.log 2⌉₊

/-- Even the last nonzero binomial tail contains at least one Fourier character. -/
theorem addressed_logTail_upper (n q : ℕ) (hq : q<n) :
    addressedLogTail n q ≤ (n:ℝ)*Real.log 2 := by
  have hp : 0 < missingFraction n q := by
    rw [missingFraction_eq_binomialTail]
    exact binomialTail_pos hq
  have hN : (0:ℝ)<(2:ℝ)^n := by positivity
  have hcard : (1:ℝ) ≤ Fintype.card (MissingFourier n q) := by
    have hc : (0:ℝ)<Fintype.card (MissingFourier n q) := (div_pos_iff_of_pos_right hN).mp hp
    exact_mod_cast (show 1 ≤ Fintype.card (MissingFourier n q) by exact_mod_cast hc)
  have hfrac : 1/(2:ℝ)^n ≤ missingFraction n q :=
    div_le_div_of_nonneg_right hcard hN.le
  have hl := Real.log_le_log (by positivity : 0 < 1/(2:ℝ)^n) hfrac
  rw [Real.log_div,Real.log_one,Real.log_pow] at hl
  · dsimp [addressedLogTail]
    linarith
  · norm_num
  · positivity

/-- The small-tail condition forces the parameter L to diverge. -/
theorem addressed_logTail_tendsto (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop, q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => addressedLogTail n (q n)) atTop atTop := by
  have hpos : ∀ᶠ n in atTop, 0 < missingFraction n (q n) := by
    filter_upwards [hq] with n hn
    rw [missingFraction_eq_binomialTail]
    exact binomialTail_pos hn
  have hh : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg,hpos⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hh)

/-- The inclusion probability tends to zero, with the printed constant 100. -/
theorem addressed_inclusion_tendsto {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => addressedInclusion (L n)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  simpa only [addressedInclusion,mul_div_assoc,mul_zero,Function.comp_apply,id_eq] using h.const_mul 100

/-- Logarithmically many address bits have vanishing relative cost. -/
theorem addressed_addressBits_ratio_tendsto :
    Tendsto (fun n => (addressedAddressBits n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hi := hn.inv_tendsto_atTop
  have hu : Tendsto (fun n : ℕ => (9/Real.log 2)*(Real.log (n:ℝ)/(n:ℝ))+(n:ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using (hl.const_mul (9/Real.log 2)).add hi
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have harg : 0 ≤ 9*Real.log (n:ℝ)/Real.log 2 := by
    apply div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
      (Real.log_pos (by norm_num)).le
  have hc := (Nat.ceil_lt_add_one harg).le
  apply (div_le_iff₀ hnR).mpr
  dsimp only [addressedAddressBits]
  convert hc using 1 <;> field_simp <;> ring

end AiMath.Quantum
