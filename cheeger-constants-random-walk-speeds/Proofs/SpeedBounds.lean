module

public import Proofs.Law

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

variable {G : Type} [Group G] {A : Finset G} {v c : ℝ}

lemma escape [Nonempty A] (a : GoodMark A) (d : 0 < A.card)
    (p : 0 < c) (u : c < 1) (low : ∀ E, (A.card*c)*E.card ≤ cost A E) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ, 0 < j → (j:ℝ)/2 ≤ mean A (k*j) (fun x => length A x) := by
  let r := 1-c^2/8
  let z := 1/(2*((A.card:ℝ)+1))
  have hr : 0 ≤ r := by unfold r; nlinarith
  have lt : r < 1 := by unfold r; nlinarith
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨k,e,hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr lt).eventually
    (ge_mem_nhds (show (0:ℝ) < z^2 by positivity))).and (eventually_gt_atTop 0)).exists
  refine ⟨k,hk,fun j hj => ?_⟩
  let t := law A (k*j)
  have bd (x : G) : t.mass x ≤ z^j := by
    have le : t.mass x ^2 ≤ (z^j)^2 := by
      refine (t.mass_sq x).trans ((law_energy a d p u low _).trans ?_)
      rw [pow_mul _ k j,← pow_mul z j 2,mul_comm j 2,pow_mul z 2 j]
      exact pow_le_pow_left₀ (pow_nonneg hr _) e j
    nlinarith [pow_nonneg hz.le j]
  let f (x : G) : ℝ := if x ∈ ball A j then 1 else 0
  have half : t.avg f ≤ 1/2 := by
    refine (t.small_set (ball A j) bd).trans ?_
    have q : ((ball A j).card:ℝ) ≤ ((A.card:ℝ)+1)^j := by exact_mod_cast ball_card A j
    refine (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ z^j)).trans ?_
    rw [← mul_pow,show ((A.card:ℝ)+1)*z = 1/2 by unfold z; field_simp]
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show 1 ≤ j from hj)).trans_eq (pow_one _)
  have le (x : G) : (j:ℝ)-j*f x ≤ length A x := by
    unfold f
    split
    · simp
    next h =>
      rw [mul_zero,sub_zero]
      exact_mod_cast (lt_of_not_ge (mt (ball_contains a x j) h)).le
  rw [← law_avg]
  refine le_trans ?_ (t.mono le)
  rw [Trial.avg_sub,Trial.avg_const,Trial.avg_mul]
  linarith [mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ j)]

theorem positive_speed (a : GoodMark A) (d : 0 < A.card)
    (p : 0 < c) (u : c < 1) (low : ∀ E, (A.card*c)*E.card ≤ cost A E)
    (h : HasSpeed A v) : 0 < v := by
  have : Nonempty A := (card_pos.mp d).to_subtype
  obtain ⟨k,p,b⟩ := escape a d p u low
  have t : Tendsto (fun j : ℕ => k*j) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => Nat.le_mul_of_pos_left j p) tendsto_id
  refine lt_of_lt_of_le (by positivity : 0 < 1/(2*(k:ℝ))) (ge_of_tendsto (h.comp t) ?_)
  filter_upwards [eventually_gt_atTop 0] with j hj
  change _ ≤ mean A (k*j) _ / ((k*j:ℕ):ℝ)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (b j hj)
  push_cast; field_simp; exact le_rfl

lemma two_step_loss (a : GoodMark A) (d : 0 < A.card) :
    mean A 2 (fun x => length A x) < 2 := by
  have p : 0 < (A.card:ℝ) := by positivity
  have ne := card_pos.mp d
  have row (x : G) (hx : x ∈ A) :
      (∑ s ∈ A, (length A (s*(x*1)):ℝ))/A.card < 2 := by
    rw [div_lt_iff₀ p]
    have h : (∑ s ∈ A, (length A (s*(x*1)):ℝ)) < ∑ _s ∈ A, (2:ℝ) := by
      refine sum_lt_sum ?_ ⟨x⁻¹,a.2.1 _ hx,by simp⟩
      intro s hs
      exact_mod_cast (Path.step hs (Path.step hx Path.nil)).upper
    simpa [mul_comm] using h
  rw [mean,mean,mean,div_lt_iff₀ p]
  exact (sum_lt_sum_of_nonempty ne row).trans_eq (by simp [mul_comm])

theorem speed_lt_one (a : GoodMark A) (d : 0 < A.card) (h : HasSpeed A v) : v < 1 := by
  have : Nonempty A := (card_pos.mp d).to_subtype
  let g (x : A) := x.val
  have inj : Function.Injective g := Subtype.val_injective
  have q := has_rate inj
  rw [mark_subtype] at q
  rw [tendsto_nhds_unique h q]
  refine lt_of_le_of_lt (rate_le g (show 2 ≠ 0 by decide)) ?_
  have e := mean_words inj 2 (fun x => (length (alphabetSet g) x:ℝ))
  unfold travel wordCost
  rw [← e,mark_subtype]
  push_cast
  linarith [two_step_loss a d]

end Cheeger.Speed
