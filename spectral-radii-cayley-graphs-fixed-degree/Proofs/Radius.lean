module
public import Proofs.Tensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real Topology

theorem supermul (S : I → G) (m n : ℕ) :
    steps S m 1 * steps S n 1 ≤ steps S (m+n) 1 := by
  suffices ∀ g, steps S m g * steps S n 1 ≤ steps S (m+n) g from this 1
  intro g
  induction m generalizing g with
  | zero =>
    simp only [steps_zero,mass,zero_add]
    split
    · subst g;simp
    · rw [zero_mul]; exact nn _ _ _
  | succ m ih =>
    rw [Nat.succ_add,steps_succ,adj,Finset.sum_mul,steps_succ,adj]
    exact Finset.sum_le_sum fun _ _ => ih _

theorem mult_pow (S : I → G) (m n : ℕ) :
    (steps S m 1)^n ≤ steps S (m*n) 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (nn _ _ _)).trans (supermul S _ _)

theorem one_le_even [Nonempty I] (hm : Mark S) (n : ℕ) : 1 ≤ steps S (2*n) 1 := by
  apply le_trans _ (mult_pow S 2 n)
  rw [steps_two hm]
  exact one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := I))

/-- The order characterization of the radius equals the standard limit of
the even return counts to the reciprocal power. -/
theorem limit_steps_of_two (hm : ∀ n : ℕ, 1 ≤ steps S (2*n) 1) {b : ℝ} (hb : Top S b) :
    Tendsto (fun n : ℕ => steps S (2*n) 1 ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop (𝓝 b) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    by_cases h : a < 1
    · exact Eventually.of_forall fun n => h.trans_le (Real.one_le_rpow (hm n)
        (by positivity))
    have ap : 0 < a := by linarith
    have hc : ¬ ∀ m : ℕ, steps S m 1 ≤ a^m := fun h' => ha.not_ge (hb.2 ⟨ap.le,h'⟩)
    push Not at hc
    obtain ⟨m,hm'⟩ := hc
    have mp : m ≠ 0 := by intro e; subst m; simp [mass] at hm'
    let r := steps S m 1 / a^m
    have hr : 1 < r := (one_lt_div (pow_pos ap _)).mpr hm'
    have hn := (tendsto_pow_atTop_atTop_of_one_lt hr).comp (Nat.tendsto_div_const_atTop mp)
    filter_upwards [hn.eventually (eventually_gt_atTop (a^m)),eventually_gt_atTop 0] with n he hn'
    dsimp [Function.comp,r] at he
    rw [div_pow,← pow_mul,lt_div_iff₀ (pow_pos ap _)] at he
    have hk : a^n < steps S (m*(n/m)) 1 := by
      refine lt_of_le_of_lt ?_ (he.trans_le (mult_pow S m _))
      rw [← pow_add]
      apply pow_le_pow_right₀ (not_lt.mp h)
      have := Nat.mod_lt n (Nat.pos_of_ne_zero mp)
      have := Nat.div_add_mod n m
      omega
    have hn2 : 2*n ≠ 0 := by omega
    rw [← pow_lt_pow_iff_left₀ ap.le (Real.rpow_nonneg (nn _ _ _) _) hn2,
      Real.rpow_inv_natCast_pow (nn _ _ _) hn2]
    have h2 := supermul S (2*(m*(n/m))) (2*(n%m))
    rw [← Nat.mul_add,Nat.div_add_mod] at h2
    rw [mul_comm 2 (m*(n/m)),mul_comm 2 n] at h2
    rw [mul_comm 2 n,pow_mul]
    exact lt_of_lt_of_le ((pow_lt_pow_left₀ hk (pow_nonneg ap.le _) (by decide : 2 ≠ 0)).trans_le
      (mult_pow S _ 2)) ((le_mul_of_one_le_right (nn _ _ _) (hm (n%m))).trans h2)
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine lt_of_le_of_lt ?_ ha
    have hp : 2*n ≠ 0 := by omega
    exact (Real.rpow_le_rpow (nn _ _ _) (hb.1.2 _) (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast hb.1.1 hp)

theorem limit_steps [Nonempty I] (hm : Mark S) {b : ℝ} (hb : Top S b) :
    Tendsto (fun n : ℕ => steps S (2*n) 1 ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop (𝓝 b) :=
  limit_steps_of_two (one_le_even hm) hb

def pReturn (S : I → G) (n : ℕ) : ℝ :=
  (Finset.univ.filter fun w : Fin n → I => ((List.ofFn w).map S).prod = 1).card /
    ((Fintype.card I : ℝ)^n)

def atDegree (d : ℕ) (x : ℝ) : Prop :=
  ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G), Infinite G ∧ Group.ResiduallyFinite G ∧
    Fintype.card I = d ∧ Injective S ∧ (∀ i, S i ≠ 1) ∧ (∀ i, (S i)⁻¹ = S i) ∧
    Subgroup.closure (range S) = ⊤ ∧
    Tendsto (fun n : ℕ => pReturn S (2*n) ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop (𝓝 x)

theorem realize [Nonempty I] [Infinite G] [Group.ResiduallyFinite G] (hm : Mark S) {b : ℝ} (hb : Top S b) :
    atDegree (Fintype.card I) (b / Fintype.card I) := by
  refine ⟨G,I,_,_,S,‹Infinite G›,inferInstance,rfl,hm.inj,hm.nontriv,
    fun i => inv_eq_of_mul_eq_one_right (hm.square i),hm.gen,?_⟩
  apply ((limit_steps hm hb).div_const (Fintype.card I : ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he (k : ℕ) : pReturn S k = steps S k 1 / ((Fintype.card I : ℝ)^k) := by
    rw [steps_count]
    simp [pReturn,mass]
  rw [he,Real.div_rpow (nn _ _ _) (by positivity),Real.pow_rpow_inv_natCast
    (by positivity) (show 2*n ≠ 0 by omega)]

theorem full_finite [Finite G] (hm : Mark S) : Top S (Fintype.card I) := by
  refine top_of_super hm ⟨fun _ => 1,by simp,by simp [adj]⟩ ?_
  rintro l ⟨f,pf,hf⟩
  let := Fintype.ofFinite G
  obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have e := (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hg (g * S i) (Finset.mem_univ _)).trans (hf g)
  apply le_of_mul_le_mul_right _ (pf g)
  simpa using e

theorem Y_real {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x < d) (h : x ∈ Y d) : atDegree d (x/d) := by
  obtain ⟨G,I,_,_,S,rfl,hm,ht,hG⟩ := h
  have := Fintype.card_pos_iff.mp hd
  have : Infinite G := by
    by_contra! hh
    exact hx.ne (IsLeast.unique ht (full_finite hm))
  exact realize hm ht

end
end SpectralRadii.Walk
