module

public import Proofs.Basis

@[expose] public section

namespace JSJLocal

open Set Metric Topology Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {ξ x b : E} {ε t : ℝ}

omit [InnerProductSpace ℝ E] in
theorem depth_nonneg (hx : x ∈ closedBall (0:E) 1) : 0 ≤ depth x := by
  rw [mem_closedBall, dist_zero_right] at hx
  unfold depth
  nlinarith [norm_nonneg x]

theorem exact_depth (x b : E) (ht : 0 ≤ t) (hu : t ≤ 1) :
    depth (mix x b t) = (1-t)*depth x + t*depth b + (1-t)*t*‖x-b‖^2 := by
  unfold depth mix
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul,norm_smul,
    Real.norm_of_nonneg ht,Real.norm_of_nonneg (sub_nonneg.mpr hu),real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem mix_symm (x b : E) (t : ℝ) : mix x b t = mix b x (1-t) := by
  simp [mix, add_comm]

theorem mixed_ideal (hx : x ∈ closedBall (0:E) 1) (hb : b ∈ closedBall (0:E) 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hξ : ‖ξ‖ = 1) (hm : mix x b t = ξ) :
    x = ξ ∧ b = ξ ∨ x = ξ ∧ t = 0 ∨ b = ξ ∧ t = 1 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact .inr (.inl ⟨by simpa [mix] using hm, rfl⟩)
  rcases hu.eq_or_lt with rfl|hu
  · exact .inr (.inr ⟨by simpa [mix] using hm, rfl⟩)
  by_cases he : x = b
  · subst b
    rw [mix,← add_smul,sub_add_cancel,one_smul] at hm
    exact .inl ⟨hm,hm⟩
  have hp := strictConvex_closedBall ℝ (0:E) 1 hx hb he (sub_pos.mpr hu) ht (sub_add_cancel _ _)
  rw [interior_closedBall _ one_ne_zero, mem_ball, dist_zero_right, ← mix,hm,hξ] at hp
  exact (lt_irrefl _ hp).elim

theorem horo_bound (hξ : ‖ξ‖ = 1) (hx : x ∈ horo ξ ε) : height ξ x ≤ ε * depth x := by
  rcases hx with rfl|hx
  · simp [height,depth,hξ]
  · exact hx.le

theorem weak_horo (hξ : ‖ξ‖ = 1) (hx : x ∈ closedBall (0:E) 1) (he : 0 < ε)
    (hh : height ξ x ≤ ε/2 * depth x) : x ∈ horo ξ ε := by
  rcases (depth_nonneg hx).eq_or_lt with hd|hd
  · rw [← hd, mul_zero] at hh
    have hh' : 1 - inner ℝ ξ x = 0 := by unfold height at hh; nlinarith
    left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have he' : ‖x-ξ‖^2 = 0 := by
      rw [norm_sub_sq_real,real_inner_comm,hξ]
      unfold depth at hd
      linarith
    exact sq_eq_zero_iff.mp he'
  · exact .inr (hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hd))

theorem mixed_close (hξ : ‖ξ‖ = 1) (he : 0 < ε) (hx : x ∈ closedBall (0:E) 1)
    (hb : b ∈ closedBall (0:E) 1) (hu : t ≤ 1) (ht : 0 ≤ t)
    (ha : x ∈ horo ξ (ε/4)) (hd : b ∈ horo ξ (ε/4)) :
    mix x b t ∈ horo ξ ε := by
  apply weak_horo hξ ((convex_closedBall _ _) hx hb (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)) he
  change height ξ (mix x b t) ≤ ε/2 * depth (mix x b t)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr hu
  linarith only [height_mix ξ x b ht hu,
    mul_le_mul_of_nonneg_left (horo_bound hξ ha) ht',
    mul_le_mul_of_nonneg_left (horo_bound hξ hd) ht,
    mul_le_mul_of_nonneg_left (depth_mix x b ht hu) he.le,
    mul_nonneg (mul_nonneg ht ht') (show 0 ≤ height ξ b from sq_nonneg _)]

theorem mixed_far (hξ : ‖ξ‖ = 1) (he : 0 < ε)
    (hb : b ∈ closedBall (0:E) 1) (hu : t ≤ 1) (ht : 0 ≤ t)
    (ha : x ∈ horo ξ (ε/2)) (hd : 2*t*height ξ b < ε*(1-t)*‖x-b‖^2) :
    mix x b t ∈ horo ξ ε := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa [mix] using horo_mono (half_pos he) (half_le_self he.le) ha
  right
  rw [exact_depth x b ht.le hu]
  linarith only [height_mix ξ x b ht.le hu,
    mul_le_mul_of_nonneg_left (horo_bound hξ ha) (sub_nonneg.mpr hu),
    mul_lt_mul_of_pos_left hd ht, mul_nonneg (mul_nonneg he.le ht.le) (depth_nonneg hb)]

end JSJLocal
