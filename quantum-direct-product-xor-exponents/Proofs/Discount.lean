module

public import Proofs.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Squared/XOR pricing in the interior, at the first positive budget
and below that budget. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X A : Type} [Fintype X] [Nonempty X] [Fintype A] {n t d : ℕ}
    {enc : X → Cube A} {τ p F : Vec X} {r b s k : ℝ}

theorem coherent_discount (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s < 1)
    (hk : 0 ≤ k)
    (h : ∀ n : ℕ,0 < n → ∀ t f,Transition enc n t f → (b^2)^t * (payoff τ f)^2 ≤ k^n) :
    cohValue enc τ (s*b) ≤ k := by
  by_contra! hu
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  have hz : s*b < 1 := (mul_le_of_le_one_right hs.le hb').trans_lt hs'
  obtain ⟨T,he⟩ := coherent_exists (mul_pos hs hb) hz ha'
  refine (ha.trans_le he).not_ge (exponential_comparison (pow_pos (sub_pos.mpr hs') 2)
    (hk.trans_lt (ha.trans_le he)) hk ?_)
  intro n hn
  obtain ⟨S,hS⟩ := T.moment_repeat τ n
  have hh := S.project_discount τ hb.le hb' hs.le hs' rfl (d:=0) (k:=k^n)
    (fun _ hi => by omega) (by simpa using h n hn)
  simpa [hS] using hh

theorem delayed_discount (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s < 1)
    (h0 : ∀ j : ℕ,j < d → ¬live enc τ j)
    (h : ∀ t f, Transition enc 1 (d+t) f → (b^2)^t * (payoff τ f)^2 ≤ k) :
    (1-s)^2 * cohValue enc τ (s*b) ≤ ((s*b)^2)^d*k := by
  have hpos : 0 < (1-s)^2 := pow_pos (sub_pos.mpr hs') _
  rw [← le_div_iff₀' hpos]
  by_contra! hu
  have hz : s*b < 1 := (mul_le_of_le_one_right hs.le hb').trans_lt hs'
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  obtain ⟨T,he⟩ := coherent_exists (mul_pos hs hb) hz ha'
  obtain ⟨S,hS⟩ := T.moment_repeat τ 1
  have hh := S.project_discount τ hb.le hb' hs.le hs' rfl (d:=d) (k:=k) (by
    intro j hj f hf
    by_contra hy
    exact h0 j hj ⟨_,hf,sq_pos_of_ne_zero hy⟩) h
  rw [hS,pow_one] at hh
  exact ha.not_ge (he.trans ((le_div_iff₀' hpos).mpr hh))

omit [Fintype A] [Nonempty X] in
theorem bias_lower (enc : X → Cube A) (τ : Vec X) (r : ℝ) :
    0 ≤ biasRate enc τ r := by
  refine le_csInf ⟨_,1/2,by norm_num,by norm_num,rfl⟩ ?_
  rintro _ ⟨z,hz,hz',rfl⟩
  positivity

omit [Fintype A] [Nonempty X] in
theorem bias_upper (enc : X → Cube A) (τ : Vec X) (r : ℝ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (z^2)^r * (biasRate enc τ r)^2 ≤ cohValue enc τ z := by
  let S := {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-r) * Real.sqrt (cohValue enc τ z)}
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,hy,hy',rfl⟩
    positivity
  have ht := pow_le_pow_left₀ (bias_lower enc τ r)
    (csInf_le hb ⟨z,hz,hz',rfl⟩) 2
  rw [mul_pow,Real.sq_sqrt (coh_nonneg enc τ (pow_le_one₀ hz.le hz'.le)),
    ← Real.rpow_mul_natCast hz.le] at ht
  push_cast at ht
  rw [show -r*2 = -2*r by ring] at ht
  exact (discount_iff hz).mp ht

theorem bias_interior (hp : law p) (hF : ∀ x,F x*F x = 1) (ht : t < r)
    (h : live enc (signed p F) t) :
    (biasRate enc (signed p F) r)^2 ≤ rate (atRate (trials enc (signed p F)) r) := by
  have hr : 0 < r := (Nat.cast_nonneg _).trans_lt ht
  obtain ⟨b,hb,hb',hu⟩ := tilted_trials hp hF ht h
  let w := rate (atRate (trials enc (signed p F)) r)
  have hw : 0 < w := (trials_regular hp hF ht.le h).positive
  have hc : Continuous (fun s : ℝ => ((s*b)^2)^r*(biasRate enc (signed p F) r)^2) := by
    exact continuous_iff_continuousAt.mpr fun x => (ContinuousAt.rpow_const (by fun_prop)
      (Or.inr hr.le)).mul continuousAt_const
  have hl := hc.continuousWithinAt (x:=(1:ℝ)) (s:=Set.Iio 1)
  rw [ContinuousWithinAt] at hl
  simp only [one_mul] at hl
  apply le_of_mul_le_mul_left _ (show 0 < (b^2)^r by positivity)
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with s hs' hs
  exact (bias_upper _ _ _ (mul_pos hs hb) ((mul_le_of_le_one_right (le_of_lt hs) hb').trans_lt hs')).trans
    (coherent_discount hb hb' hs hs' (mul_nonneg (by positivity) hw.le) hu)

end DirectProduct
