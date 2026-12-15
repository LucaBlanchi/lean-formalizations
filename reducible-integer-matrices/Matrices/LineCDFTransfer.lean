module

public import Matrices.LineMain

@[expose] public section


namespace Matrices
open Real Filter
open scoped Topology
noncomputable section

private theorem log_rate_div {F : ℝ → ℝ} {a C : ℝ} {d : ℕ}
    (h : ∀ᶠ T in atTop, |F T - a * T^d * log T| ≤ C * T^d) :
    Tendsto (fun T => F T / (T^d * log T)) atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun T => C / log T) (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_const_nhds.div_atTop tendsto_log_atTop)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T ht hT
  have hp := pow_pos (zero_lt_one.trans hT) d
  have hl := log_pos hT
  rw [Real.dist_eq,div_sub' (mul_pos hp hl).ne',mul_comm _ a,abs_div,abs_of_pos (mul_pos hp hl)]
  rw [mul_assoc a] at ht
  exact (div_le_div_of_nonneg_right ht (mul_pos hp hl).le).trans_eq (by field_simp)

theorem reducibleCount_rate {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    Tendsto (fun T => (reducibleCount n b T : ℝ) / (T^(n^2-n+1) * log T))
      atTop (𝓝 (lineConstant n b)) := by
  obtain ⟨C,h⟩ := Asymptotics.isBigO_iff.mp (reducibleCount_asymptotic hn b)
  apply log_rate_div (C := C)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with T ht hT
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hT _)] at ht

theorem line_cdf_transfer {n : ℕ} (hn : 3 ≤ n) (b : Body) (F : ℝ → ℝ → ℝ)
    (hm : ∀ T, Monotone (F T))
    (hb : ∀ T x, 0 ≤ F T x ∧ F T x ≤ (reducibleCount n b T : ℝ))
    (he : ∀ x : ℝ, 0 < x → x ≤ (n:ℝ)-1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      |2 * F T x - T^(n^2-n+1) * harmonicLines n b (T^x)| ≤ C*T^(n^2-n+1)) (x : ℝ) :
    Tendsto (fun T => F T x / (reducibleCount n b T : ℝ)) atTop
      (𝓝 (min 1 (max 0 (x/((n:ℝ)-1))))) := by
  let d := n^2-n+1
  let l := (n:ℝ)-1
  have hl : 0 < l := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  let f := fun T x => F T x / (reducibleCount n b T : ℝ)
  have hc := lineConstant_pos (by omega : 1 < n) b
  have hmid (y : ℝ) (hy : 0 < y) (hy' : y ≤ l) : Tendsto (fun T => f T y) atTop (𝓝 (y/l)) := by
    obtain ⟨C,_,hf⟩ := he y hy hy'
    obtain ⟨B,_,hB⟩ := harmonicLines_error (by omega : 2 < n) b
    have hu : Tendsto (fun T => F T y / (T^d * log T)) atTop (𝓝 (y/l * lineConstant n b)) := by
      apply log_rate_div (C := (C+B)/2)
      filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
      have hT : 1 < T := by linarith
      have hp := zero_lt_one.trans hT
      have hh := hB (T^y) (one_le_rpow hT.le hy.le)
      rw [log_rpow hp] at hh
      have h' := mul_le_mul_of_nonneg_left hh (pow_pos hp d).le
      rw [← abs_of_pos (pow_pos hp d),← abs_mul,abs_of_pos (pow_pos hp d)] at h'
      have hs : y/l * lineConstant n b = y * (lineAngularMass n b / realZetaNat n) / 2 := by
        unfold lineConstant
        change y/l * (l * lineAngularMass n b / (2 * realZetaNat n)) = _
        have := realZetaNat_pos (n := n) (by omega)
        field_simp
      rw [hs]
      have hF : |2 * F T y - T^d * harmonicLines n b (T^y)| ≤ C*T^d := hf ht
      rw [abs_le] at h' hF ⊢
      constructor <;> linarith
    have hh := hu.div (reducibleCount_rate hn b) hc.ne'
    rw [mul_div_cancel_right₀ _ hc.ne'] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have hp : 0 < T^d * log T := mul_pos (pow_pos (zero_lt_one.trans ht) _) (log_pos ht)
    exact div_div_div_cancel_right₀ hp.ne' _ _
  have hmon (T) : Monotone (f T) := fun _ _ h =>
    div_le_div_of_nonneg_right (hm T h) (Nat.cast_nonneg _)
  have hnon (T x) : 0 ≤ f T x := div_nonneg (hb T x).1 (Nat.cast_nonneg _)
  have hle (T x) : f T x ≤ 1 := div_le_one_of_le₀ (hb T x).2 (Nat.cast_nonneg _)
  change Tendsto (fun T => f T x) atTop (𝓝 (min 1 (max 0 (x/l))))
  by_cases hx : 0 < x
  · rw [max_eq_right (div_pos hx hl).le]
    rcases le_total x l with h|h
    · rw [min_eq_right ((div_le_one hl).mpr h)]
      exact hmid x hx h
    rw [min_eq_left ((one_le_div hl).mpr h)]
    have hh := hmid l hl le_rfl
    rw [div_self hl.ne'] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun T => hmon T h) (fun T => hle T x)
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hl.le),min_eq_right zero_le_one]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun T => ha.trans_le (hnon T x))
  · intro a ha
    let y := min a 1/2 * l
    have hm : 0 < min a 1 := lt_min ha zero_lt_one
    have hp : 0 < y := mul_pos (by linarith) hl
    have hy : y ≤ l := mul_le_of_le_one_left hl.le (by linarith [min_le_right a (1:ℝ)])
    have hy' : y/l < a := by
      unfold y
      rw [mul_div_cancel_right₀ _ hl.ne']
      linarith [min_le_left a (1:ℝ)]
    filter_upwards [(hmid y hp hy).eventually (gt_mem_nhds hy')] with T ht
    exact lt_of_le_of_lt (hmon T ((le_of_not_gt hx).trans hp.le)) ht

end
end Matrices
