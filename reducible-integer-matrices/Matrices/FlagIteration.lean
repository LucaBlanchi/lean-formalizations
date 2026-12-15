module

public import Matrices.FlagJoin

@[expose] public section


namespace Matrices
open Module

private theorem graph_step_pos {n : ℕ} (W : RatSpace n) (d t Q : ℕ)
    (hd : 0 < d) (ht : 0 < t) (hn : finrank ℚ W + (d+t) = n) :
    ∃ S : Finset (RatSpace n),
      (∀ U ∈ S, W ≤ U ∧ finrank ℚ U = finrank ℚ W + d ∧
        rationalHeight U ≤ rationalHeight W * graphCutoff (t-1) (d-1) * Q) ∧
      Real.log (Q+1) / 2 ≤ graphCost (t-1) (d-1) ^ (d+t) * rationalHeight W ^ t *
        ∑ U ∈ S, 1 / rationalHeight U ^ (d+t) := by
  have he : t-1 + (d-1) + 2 = d+t := by omega
  simpa only [he, Nat.sub_add_cancel hd, Nat.sub_add_cancel ht] using
    rational_graph_extensions W (t-1) (d-1) Q (by omega)

theorem weighted_flag_iteration {r : ℕ} (m : Fin (r+1) → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ {n : ℕ} (W : RatSpace n) (Q : ℕ),
      1 ≤ Q → finrank ℚ W + (∑ i, m i) = n →
      ∃ s : Finset (Fin r → RatSpace n),
        (∀ F ∈ s, flagSteps m W F ∧ ∀ i, rationalHeight (F i) ≤ rationalHeight W * (A * Q)^r) ∧
        (Real.log (Q+1) / 2)^r ≤ C * rationalHeight W ^ chainTailSum m *
          ∑ F ∈ s, 1 / chainHeight m F := by
  classical
  induction r with
  | zero =>
    refine ⟨1,1,le_rfl,one_pos,?_⟩
    intro n W Q _ _
    refine ⟨{fun _ => W}, ?_, ?_⟩
    · intro F _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · simp [chainTailSum, chainHeight]
  | succ r ih =>
    obtain ⟨A,C,hA,hC,hrec⟩ := ih (chainTail m) (fun i => hm i.succ)
    let d := m 0
    let t := chainTailSum m
    let B := graphCost (t-1) (d-1) ^ (d+t)
    let D := graphCutoff (t-1) (d-1)
    have hB : 0 < B := pow_pos (graphCost_pos _ _) _
    refine ⟨max A D,B*C,hA.trans (le_max_left _ _),mul_pos hB hC,?_⟩
    intro n W Q hQ hn
    rw [Fin.sum_univ_succ] at hn
    obtain ⟨S,hS,hweight⟩ := graph_step_pos W d t Q (hm 0) (chainTailSum_pos hm) hn
    have hh (U) (hU : U ∈ S) := hrec U Q hQ (by
      rw [(hS U hU).2.1, add_assoc]
      exact hn)
    choose! T hs ht using hh
    refine ⟨joinFlags S T, ?_, ?_⟩
    · intro F hF
      obtain ⟨⟨U,F'⟩,hp,rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨hU,hF'⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hle,hd,hbound⟩ := hS U hU
      obtain ⟨hstep,hsize⟩ := hs U hU F' hF'
      refine ⟨flagSteps_cons hle hd hstep, ?_⟩
      have hw := rationalHeight_pos W
      have hu := rationalHeight_pos U
      have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
      have h₁ : 1 ≤ max A D * (Q:ℝ) := one_le_mul_of_one_le_of_one_le
        (hA.trans (le_max_left _ _)) hq
      have h₂ : rationalHeight U ≤ rationalHeight W * (max A D * (Q:ℝ)) := by
        rw [← mul_assoc]
        exact hbound.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hw.le) (Nat.cast_nonneg _))
      intro i
      rw [pow_succ', ← mul_assoc]
      cases i using Fin.cases with
      | zero => exact h₂.trans (le_mul_of_one_le_right
          (mul_nonneg hw.le (zero_le_one.trans h₁)) (one_le_pow₀ h₁))
      | succ i =>
        exact (hsize i).trans (mul_le_mul h₂
          (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hA) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) _)
          (pow_nonneg (mul_nonneg (zero_le_one.trans hA) (Nat.cast_nonneg _)) _)
          (hu.le.trans h₂))
    · rw [mul_right_comm B C]
      exact joinFlags_mass S T m (mul_nonneg hB.le (pow_nonneg (rationalHeight_pos W).le _))
        (div_nonneg (Real.log_nonneg (by simp)) (by norm_num)) hweight ht

end Matrices
