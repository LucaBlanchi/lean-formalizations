module

public import Proofs.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding the number of phase calls to the next even integer changes
the upper bound by a fixed multiplicative loss. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X A : Type} [Fintype X] [Nonempty X] {n t : ℕ} {enc : X → Cube A}
    {τ p F : Vec X} {r b z : ℝ} {f : Word X n → ℝ}

theorem ceiling_even (r : ℝ) (n : ℕ) :
    ⌊r * n⌋₊ ≤ 2*⌈r*n/2⌉₊ := by
  by_cases hr : 0 ≤ r*n
  · have hh : (⌊r*n⌋₊ : ℝ) ≤ 2*⌈r*n/2⌉₊ := by
      linarith [Nat.floor_le hr,Nat.le_ceil (r*n/2)]
    exact_mod_cast hh
  simp [Nat.floor_eq_zero.mpr (by linarith : r*n < 1)]

omit [Fintype X] [Nonempty X] in
theorem Transition.experiment (h : Transition enc n ⌊r*n⌋₊ f) : Interfere enc n ⌈r*n/2⌉₊ f :=
  two_way.mpr (h.pad (ceiling_even r n))

theorem rounding_loss (h : Interfere enc n ⌈r*n/2⌉₊ f) (hr : 0 ≤ r)
    (hz : 0 < z) (hz' : z < 1) (τ : Vec X) :
    (z^2)^2 * (payoff τ f)^2 ≤ ((z^(-r) * Real.sqrt (cohValue enc τ z))^2)^n := by
  have hh : z^2 ≤ 1 := pow_le_one₀ hz.le hz'.le
  have he := (two_way.mp h).bound hh τ
  have hc : ((2*⌈r*n/2⌉₊:ℕ):ℝ) ≤ r*n+2 := by
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ r*n/2 by positivity)]
  have hs := Real.rpow_le_rpow_of_exponent_ge (show 0 < z^2 by positivity) hh hc
  rw [Real.rpow_natCast, Real.rpow_add (by positivity),Real.rpow_mul_natCast (by positivity),
    Real.rpow_two] at hs
  rw [mul_pow,Real.sq_sqrt (coh_nonneg enc τ hh),← Real.rpow_mul_natCast hz.le]
  push_cast
  have hw : z^(-r*2) = ((z^2)^r)⁻¹ := by
    rw [show -r*2=-(↑(2:ℕ)*r) by push_cast;ring,Real.rpow_neg hz.le,Real.rpow_natCast_mul hz.le]
  rw [hw,mul_pow,inv_pow,le_inv_mul_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans he

omit [Nonempty X] in
theorem priorBias_nonneg (enc : X → Cube A) (τ : Vec X) (r : ℝ) (n : ℕ) :
    0 ∈ priorBias enc τ r n := by
  exact ⟨_,two_way.mpr (zero_transition enc n _),by simp [payoff]⟩

omit [Nonempty X] in
theorem priorBias_bdd (enc : X → Cube A) (hp : law p) (hF : ∀ x,F x*F x=1) (r : ℝ) (n : ℕ) :
    BddAbove (priorBias enc (signed p F) r n) := by
  refine ⟨1,?_⟩
  rintro a ⟨g,hg,he⟩
  exact he.trans (le_trans (le_abs_self _) (signed_bounded hp hF (two_way.mp hg).bounded))

omit [Nonempty X] in
theorem priorBias_score (hp : law p) (hF : ∀ x,F x*F x=1)
    (h : Transition enc n ⌊r*n⌋₊ f) :
    |payoff (signed p F) f| ≤ sSup (priorBias enc (signed p F) r n) := by
  rw [abs_le]
  have hb := priorBias_bdd enc hp hF r n
  exact ⟨neg_le.mp (le_csSup hb ⟨_,h.opposite.experiment,by simp [payoff,mul_neg,sum_neg_distrib]⟩),
    le_csSup hb ⟨_,h.experiment,le_rfl⟩⟩

theorem upper_decay (hr : 0 ≤ r) (ha : biasRate enc τ r < b) :
    ∀ᶠ n in atTop, root (priorBias enc τ r) n < b := by
  obtain ⟨a,h₁,h₂⟩ := exists_between ha
  have hap := (bias_lower _ _ _).trans_lt h₁
  obtain ⟨_,⟨z,hz,hz',rfl⟩,hl⟩ := exists_lt_of_csInf_lt
    (show ({c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-r) * Real.sqrt (cohValue enc τ z)} : Set ℝ).Nonempty
      from ⟨_,1/2,by norm_num,by norm_num,rfl⟩) h₁
  let c := z^(-r) * Real.sqrt (cohValue enc τ z)
  have hc : 0 ≤ c := by unfold c;positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (sq_nonneg c) (sq_nonneg a)) ((div_lt_one (by positivity)).mpr
      (pow_lt_pow_left₀ (show c < a from hl) hc (by decide : 2 ≠ 0)))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_lt_nhds
    (show (0:ℝ) < (z^2)^2 by positivity))] with n hn he
  rw [div_pow,div_lt_iff₀ (by positivity),pow_right_comm a] at he
  have hu : a^n ∈ upperBounds (priorBias enc τ r n) := by
    rintro u ⟨f,hf,hu⟩
    refine hu.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_)
    exact le_of_mul_le_mul_left ((rounding_loss hf hr hz hz' τ).trans he.le) (by positivity)
  have hh := le_csSup (show BddAbove (priorBias enc τ r n) from ⟨_,hu⟩) (priorBias_nonneg enc τ r n)
  refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ hn.ne' hap.le ?_) h₂
  rw [root,Real.rpow_inv_natCast_pow hh hn.ne']
  exact csSup_le ⟨0,priorBias_nonneg enc τ r n⟩ hu

theorem bias_limit [Fintype A] (enc : X → Cube A) (hp : law p) (hF : ∀ x,F x*F x=1)
    (hr : 0 ≤ r) :
    Tendsto (root (priorBias enc (signed p F) r)) atTop (𝓝 (biasRate enc (signed p F) r)) := by
  let B := priorBias enc (signed p F) r
  let S := atRate (trials enc (signed p F)) r
  have hn (n) : 0 ≤ sSup (B n) := le_csSup (priorBias_bdd enc hp hF r n) (priorBias_nonneg _ _ _ _)
  have he (n) : 0 ≤ root B n := Real.rpow_nonneg (hn n) _
  rw [tendsto_order]
  refine ⟨?_,fun a ha => upper_decay hr ha⟩
  intro a ha
  by_cases h : a < 0
  · exact Eventually.of_forall fun n => h.trans_le (he n)
  have h0 := le_of_not_gt h
  rcases bias_alternative (enc:=enc) hp hF hr with h|⟨hs,hb⟩
  · exact False.elim (ha.not_ge (h.le.trans h0))
  have hl := (pow_lt_pow_left₀ ha h0 (by decide : 2 ≠ 0)).trans_le hb
  filter_upwards [eventually_gt_atTop 0,hs.limit.eventually (eventually_gt_nhds hl)] with n hN hu
  have hh : sSup (S n) ≤ (sSup (B n))^2 := by
    refine csSup_le (by obtain ⟨_,_,h⟩ := hs.base;exact ⟨_,h n⟩) ?_
    rintro _ ⟨f,hf,hb⟩
    refine hb.trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (priorBias_score hp hF hf) _
  have hx : root S n ≤ (root B n)^2 := by
    refine le_of_pow_le_pow_left₀ hN.ne' (sq_nonneg _) ?_
    rw [root,Real.rpow_inv_natCast_pow (hs.sup_pos n).le hN.ne',pow_right_comm,root,
      Real.rpow_inv_natCast_pow (hn n) hN.ne']
    exact hh
  exact lt_of_not_ge (fun h => (hu.trans_le hx).not_ge (pow_le_pow_left₀ (he n) h _))

end DirectProduct
