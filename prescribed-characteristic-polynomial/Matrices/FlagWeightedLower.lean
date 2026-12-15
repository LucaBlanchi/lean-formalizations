module

public import Matrices.FlagIteration

@[expose] public section


namespace Matrices
open Real Filter Module

theorem flag_cutoff {A T : ℝ} (e : ℕ) (hA : 1 ≤ A) (hT : 1 ≤ T) (hbig : A^(4*e) ≤ T) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (A * Q)^e ≤ √T ∧
      log T ≤ 8 * ((e:ℝ)+1) * (log (Q+1) / 2) := by
  let x := log T / (4 * ((e:ℝ)+1))
  have hx : 0 ≤ x := div_nonneg (log_nonneg hT) (by positivity)
  have he : x * (4 * ((e:ℝ)+1)) = log T := div_mul_cancel₀ _ (by positivity)
  let Q := ⌊exp x⌋₊
  have hq : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hx)
  have hq' : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have ht := zero_lt_one.trans_le hT
  have ha := zero_lt_one.trans_le hA
  refine ⟨Q,hq,?_,?_⟩
  · have hl : log Q ≤ x := (log_le_log hq' (Nat.floor_le (exp_pos x).le)).trans_eq (log_exp _)
    have h := log_le_log (pow_pos ha _) hbig
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [← log_le_log_iff (pow_pos (mul_pos ha hq') _) (sqrt_pos_of_pos ht),
      log_pow, log_mul ha.ne' hq'.ne', log_sqrt ht.le]
    linarith only [h, he, hx, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg e)]
  · have hl : x ≤ log (Q+1) := (log_exp x).symm.trans_le
      (log_le_log (exp_pos x) (Nat.lt_floor_add_one _).le)
    linarith only [he, mul_le_mul_of_nonneg_left hl (show 0 ≤ (e:ℝ)+1 by positivity)]

/-- A logarithmic lower bound for the reciprocal anticanonical heights
of rational flags with positive increments and height at most √T. -/
theorem weighted_flag_lower {n r : ℕ} (m : Fin (r+1) → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∑ i, m i = n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∃ s : Finset (Fin r → RatSpace n),
        (∀ F ∈ s, flagSteps m ⊥ F ∧ chainHeight m F ≤ √T) ∧
        (log T)^r ≤ C * ∑ F ∈ s, 1 / chainHeight m F := by
  obtain ⟨A,C,hA,hC,h⟩ := weighted_flag_iteration m hm
  let e := r * ∑ i : Fin r, (m i.castSucc + m i.succ)
  refine ⟨(8 * ((e:ℝ)+1))^r * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (A^(4*e))] with T ht hb
  obtain ⟨Q,hq,hcut,hlog⟩ := flag_cutoff e hA ht hb
  obtain ⟨s,hs,hweight⟩ := h (⊥ : RatSpace n) Q hq (by simp [hn])
  simp only [rationalHeight_bot, one_pow, mul_one, one_mul] at hs hweight
  refine ⟨s,?_,?_⟩
  · intro F hF
    obtain ⟨hstep,hsize⟩ := hs F hF
    refine ⟨hstep, (chainHeight_le m F hsize).trans ?_⟩
    rw [← pow_mul]
    exact hcut
  · refine (pow_le_pow_left₀ (log_nonneg ht) hlog r).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hweight (by positivity)

end Matrices
