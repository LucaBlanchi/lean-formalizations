module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite-dimensional dual estimates used in §3. These theorems do not assert
that the SOS cone is closed or identify its dual; those are separate bridges. -/
namespace AiMath.Quantum
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def negativeMass (l : ι → ℝ) : ℝ := ∑ i, max 0 (-l i)
noncomputable def absoluteMass (l : ι → ℝ) : ℝ := ∑ i, |l i|
noncomputable def pairing (l p : ι → ℝ) : ℝ := ∑ i, l i * p i

/-- The box lower bound, before normalization of the dual vector. -/
theorem pairing_box_lower (l p : ι → ℝ) (d : ℝ)
    (hp : ∀ i, d ≤ p i ∧ p i ≤ 1-d) :
    d * absoluteMass l - negativeMass l ≤ pairing l p := by
  have hpoint : ∀ i, d * |l i| - max 0 (-l i) ≤ l i * p i := by
    intro i
    rcases le_total 0 (l i) with h | h
    · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left (hp i).1 h]
    · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
      nlinarith [mul_le_mul_of_nonpos_left (hp i).2 h]
  simpa [pairing, absoluteMass, negativeMass, Finset.mul_sum, Finset.sum_sub_distrib]
    using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)

/-- A normalized dual vector is nonnegative on the whole d-box if its negative
mass is at most d. No assumption on cone membership is hidden here. -/
theorem pairing_box_nonneg (l p : ι → ℝ) (d : ℝ)
    (hnorm : absoluteMass l = 1) (hmass : negativeMass l ≤ d)
    (hp : ∀ i, d ≤ p i ∧ p i ≤ 1-d) : 0 ≤ pairing l p := by
  have h := pairing_box_lower l p d hp
  rw [hnorm] at h
  linarith

noncomputable def negativeIndicator (l : ι → ℝ) (i : ι) : ℝ :=
  if l i < 0 then 1 else 0

/-- Approximation of the negative-set indicator detects the negative dual mass. -/
theorem pairing_indicator_upper (l p : ι → ℝ) (e : ℝ)
    (hp : ∀ i, |p i - negativeIndicator l i| ≤ e) :
    pairing l p ≤ e * absoluteMass l - negativeMass l := by
  have hpoint : ∀ i, l i * p i ≤ e * |l i| - max 0 (-l i) := by
    intro i
    by_cases h : l i < 0
    · have hpi := (abs_le.mp (hp i)).1
      simp only [negativeIndicator, if_pos h] at hpi
      rw [abs_of_neg h, max_eq_right (neg_nonneg.mpr h.le)]
      nlinarith [mul_le_mul_of_nonpos_left hpi h.le]
    · have hli : 0 ≤ l i := le_of_not_gt h
      have hpi := (abs_le.mp (hp i)).2
      simp only [negativeIndicator, if_neg h, sub_zero] at hpi
      rw [abs_of_nonneg hli, max_eq_left (neg_nonpos.mpr hli)]
      nlinarith [mul_le_mul_of_nonneg_left hpi hli]
  simpa [pairing, absoluteMass, negativeMass, Finset.mul_sum, Finset.sum_sub_distrib]
    using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)

/-- The lower-bound direction of §3's dual formula, with the exact prerequisite
`pairing l p ≥ 0` exposed rather than supplied as an unproved cone theorem. -/
theorem negativeMass_le_error (l p : ι → ℝ) (e : ℝ)
    (hnorm : absoluteMass l = 1) (hdual : 0 ≤ pairing l p)
    (hp : ∀ i, |p i - negativeIndicator l i| ≤ e) : negativeMass l ≤ e := by
  have h := pairing_indicator_upper l p e hp
  rw [hnorm] at h
  linarith

/-- The affine Boolean approximant and its complement lie in the same box. -/
theorem boolean_affine_box (f : ι → Bool) (d : ℝ) (hd : d ≤ 1/2) (i : ι) :
    let p : ℝ := d + (1-2*d)*(if f i then 1 else 0)
    (d ≤ p ∧ p ≤ 1-d) ∧ (d ≤ 1-p ∧ 1-p ≤ 1-d) := by
  cases h : f i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> constructor <;> linarith

/-- The polar cone written directly as finite linear inequalities. -/
def dualInequalities (D : Set (ι → ℝ)) (p : ι → ℝ) : Prop :=
  ∀ l ∈ D, 0 ≤ pairing l p

/-- Feasibility at uniform error e, including both outcome probabilities. -/
def universalApproximation (C : (ι → ℝ) → Prop) (e : ℝ) : Prop :=
  ∀ f : ι → Bool, ∃ p : ι → ℝ,
    C p ∧ C (fun i => 1-p i) ∧ ∀ i, |p i - (if f i then 1 else 0)| ≤ e

/-- Exact minimax equivalence for a cone presented by its dual inequalities.
The remaining bridge for the paper is to identify this cone with actual SOS. -/
theorem universalApproximation_dual_iff (D : Set (ι → ℝ)) (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1/2) :
    universalApproximation (dualInequalities D) d ↔
      ∀ l ∈ D, negativeMass l ≤ d * absoluteMass l := by
  classical
  constructor
  · intro h l hl
    let f : ι → Bool := fun i => decide (l i < 0)
    obtain ⟨p,hp,_,he⟩ := h f
    have hb : ∀ i, |p i-negativeIndicator l i| ≤ d := by
      intro i
      simpa only [f, negativeIndicator, decide_eq_true_eq] using he i
    have hu := pairing_indicator_upper l p d hb
    have hnon := hp l hl
    linarith
  · intro h f
    let p : ι → ℝ := fun i => d+(1-2*d)*(if f i then 1 else 0)
    have hp : ∀ i, (d ≤ p i ∧ p i ≤ 1-d) ∧
        (d ≤ 1-p i ∧ 1-p i ≤ 1-d) := boolean_affine_box f d hd1
    refine ⟨p, ?_, ?_, ?_⟩
    · intro l hl
      have hb := pairing_box_lower l p d (fun i => (hp i).1)
      linarith [h l hl]
    · intro l hl
      have hb := pairing_box_lower l (fun i => 1-p i) d (fun i => (hp i).2)
      linarith [h l hl]
    · intro i
      dsimp [p]
      cases hfi : f i <;> simp only [hfi, Bool.false_eq_true, ↓reduceIte] <;>
        rw [abs_le] <;> constructor <;> linarith

/-- The half-mass bound follows from the dual constraint on the constant one. -/
theorem negativeMass_le_half_absoluteMass (l : ι → ℝ)
    (hone : 0 ≤ pairing l (fun _ => 1)) :
    negativeMass l ≤ absoluteMass l / 2 := by
  have hid : absoluteMass l = pairing l (fun _ => 1) + 2*negativeMass l := by
    simp only [absoluteMass, pairing, negativeMass, mul_one, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (l i) with h | h
    · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]; ring
    · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]; ring
  linarith

#print axioms pairing_box_lower
#print axioms pairing_indicator_upper
#print axioms negativeMass_le_error
#print axioms universalApproximation_dual_iff
#print axioms negativeMass_le_half_absoluteMass
end AiMath.Quantum
