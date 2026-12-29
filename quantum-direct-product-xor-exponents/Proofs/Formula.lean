module

public import Proofs.Extraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact infimum over one-letter metrics. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X Y A : Type} [Fintype X] [Nonempty X] [Fintype A] [Fintype Y] [Nonempty Y]
    {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {r c : ℝ}

theorem close_zero (ok : ∀ x,∃ y,R x y) (hp : law p)
    (h : ∀ z : ℝ,0 < z → z < 1 → c ≤ value enc R p z) :
    c ≤ rate (prior (tasks enc R 0) p) := by
  let w := rate (prior (tasks enc R 0) p)
  have hh := prior_regular (closed_search enc ok (le_refl 0)) hp
  have hw : 0 < w := hh.positive
  have hw' : w ≤ 1 := hh.le_one
  have ha (t : ℕ) (f : Word X 1 → ℝ) (hf : Search enc R 1 t f) :
      (w^2)^t * payoff p f ≤ w := by
    by_cases ht : t = 0
    · rw [ht,pow_zero,one_mul]
      have hF : f ∈ tasks enc R 0 1 := hf.pad (by simp [ht])
      simpa only [pow_one] using hh.exponential (by decide : 0 < 1)
        (show payoff p f ∈ prior (tasks enc R 0) p 1 from ⟨f,hF,le_rfl⟩)
        (le_payoff hp fun x => (hf.bounded x).1)
    have ht' : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    refine le_trans (mul_le_of_le_one_right (by positivity) (payoff_le hp fun x => (hf.bounded x).2)) ?_
    have he := pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hw.le hw' (n:=2)) ht'
    exact he.trans (by rw [pow_one,sq];exact mul_le_of_le_one_left hw.le hw')
  have hc : Continuous (fun s : ℝ => (1-s)^2*c) := by fun_prop
  have hl := hc.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
  rw [ContinuousWithinAt] at hl
  simp only [sub_zero,one_pow,one_mul] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
  have hu := small_discount hp hw hw' hs hs' ha
  exact le_trans (mul_le_mul_of_nonneg_left (h _ (mul_pos hs hw)
    ((mul_le_of_le_one_right (le_of_lt hs) hw').trans_lt hs')) (sq_nonneg _)) hu

theorem close_price (ok : ∀ x,∃ y,R x y) (hp : law p) (hr : 0 ≤ r)
    (h : ∀ z : ℝ,0 < z → z < 1 → (z^2)^r * c ≤ value enc R p z) :
    c ≤ rate (prior (tasks enc R r) p) := by
  rcases hr.eq_or_lt with he|hr
  · subst r
    apply close_zero ok hp
    intro z hz hz'
    simpa using h z hz hz'
  obtain ⟨b,hb,hb',hu⟩ := tilted_search (enc:=enc) ok hp hr
  let w := rate (prior (tasks enc R r) p)
  have hw : 0 < w := (prior_regular (closed_search enc ok hr.le) hp).positive
  have hc : Continuous (fun s : ℝ => ((s*b)^2)^r*c) := by
    exact continuous_iff_continuousAt.mpr fun x => (ContinuousAt.rpow_const (by fun_prop)
      (Or.inr hr.le)).mul continuousAt_const
  have hl := hc.continuousWithinAt (x:=(1:ℝ)) (s:=Set.Iio 1)
  rw [ContinuousWithinAt] at hl
  simp only [one_mul] at hl
  apply le_of_mul_le_mul_left _ (show 0 < (b^2)^r by positivity)
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with s hs' hs
  exact (h _ (mul_pos hs hb) ((mul_le_of_le_one_right (le_of_lt hs) hb').trans_lt hs')).trans
    (discounted hp hb hb' hs hs' (mul_nonneg (by positivity) hw.le) hu)

theorem discount_iff {z r a b : ℝ} (hz : 0 < z) :
    a ≤ z^(-2*r) * b ↔ (z^2)^r * a ≤ b := by
  have e : z^(-2*r) = ((z^2)^r)⁻¹ := by
    rw [neg_mul,Real.rpow_neg hz.le,← Real.rpow_natCast_mul hz.le]
    norm_num
  rw [e,le_inv_mul_iff₀ (by positivity : 0 < (z^2)^r)]

theorem optimization (ok : ∀ x,∃ y,R x y) (hp : law p) (hr : 0 ≤ r) :
    IsGLB {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-2*r) * value enc R p z}
      (rate (prior (tasks enc R r) p)) := by
  constructor
  · rintro _ ⟨z,hz,hz',rfl⟩
    exact (discount_iff hz).mpr (upper_price ok hp hr hz hz'.le)
  intro a ha
  exact close_price ok hp hr fun z hz hz' => (discount_iff hz).mp (ha ⟨z,hz,hz',rfl⟩)

end DirectProduct
