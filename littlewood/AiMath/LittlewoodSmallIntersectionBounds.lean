module

public import AiMath.LittlewoodPeriodicDivisorAsymptotics
public import OdlyzkoPoonen.Analysis.AffineHalfPowerExpansion

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

theorem nat_rpow_isBigO_add_one (a : ℝ) :
    (fun n : ℕ => (n:ℝ)^a)=O[atTop] (fun n : ℕ => ((n+1:ℕ):ℝ)^a) := by
  simpa only [one_mul] using (nat_affine_rpow_isTheta (by omega : 0<1) 1 a).symm.isBigO

theorem nat_add_one_rpow_isBigO {a b : ℝ} (hab : a≤b) :
    (fun n : ℕ => ((n+1:ℕ):ℝ)^a)=O[atTop] (fun n : ℕ => ((n+1:ℕ):ℝ)^b) := by
  apply IsBigO.of_norm_eventuallyLE
  apply Filter.Eventually.of_forall
  intro n
  have hn : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast (show 1≤n+1 by omega)
  have hn0 : (0:ℝ)≤((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn0 a),abs_of_nonneg (Real.rpow_nonneg hn0 b)]
  exact Real.rpow_le_rpow_of_exponent_le hn hab

/-- Every distinct cyclotomic pair of total degree at least three has the
error order needed in the full-sequence expansion. -/
theorem cyclotomic_pair_three_halves {a b : ℕ} (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (hdeg : 3≤a.totient+b.totient) :
    (fun n : ℕ => signProbability n (fun p => cyclotomic a ℤ ∣ p ∧ cyclotomic b ℤ ∣ p))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2)) := by
  have hpos : ∀ k∈({a,b}:Finset ℕ),0<k := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hraw := signProbability_cyclotomic_intersection_isBigO {a,b} hpos
  have h : (fun n : ℕ => signProbability n (fun p => cyclotomic a ℤ ∣ p ∧ cyclotomic b ℤ ∣ p))=O[atTop]
      (fun n : ℕ => (n:ℝ)^(-((a.totient:ℝ)+b.totient)/2)) := by
    simpa [hne] using hraw
  have hscale : (fun n : ℕ => (n:ℝ)^(-((a.totient:ℝ)+b.totient)/2))=O[atTop]
      (fun n : ℕ => (n:ℝ)^(-(3:ℝ)/2)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn
    have hd : (3:ℝ)≤(a.totient:ℝ)+b.totient := by exact_mod_cast hdeg
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  exact (h.trans hscale).trans (nat_rpow_isBigO_add_one _)

/-- Sum of the nine pair errors left after cancelling the pair (1,2)
against the single event of order four. -/
noncomputable def smallCyclotomicPairError (n : ℕ) : ℝ :=
  signProbability n (fun p => cyclotomic 1 ℤ ∣ p ∧ cyclotomic 4 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 1 ℤ ∣ p ∧ cyclotomic 3 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 1 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 2 ℤ ∣ p ∧ cyclotomic 4 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 2 ℤ ∣ p ∧ cyclotomic 3 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 2 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 4 ℤ ∣ p ∧ cyclotomic 3 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 4 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p)+
  signProbability n (fun p => cyclotomic 3 ℤ ∣ p ∧ cyclotomic 6 ℤ ∣ p)

theorem smallCyclotomicPairError_isBigO : smallCyclotomicPairError=O[atTop]
    (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2)) := by
  have hp (a b : ℕ) (ha : 0<a) (hb : 0<b) (hne : a≠b) (hd : 3≤a.totient+b.totient) :=
    cyclotomic_pair_three_halves ha hb hne hd
  have h := ((((((((hp 1 4 (by decide) (by decide) (by decide) (by decide)).add
    (hp 1 3 (by decide) (by decide) (by decide) (by decide))).add
    (hp 1 6 (by decide) (by decide) (by decide) (by decide))).add
    (hp 2 4 (by decide) (by decide) (by decide) (by decide))).add
    (hp 2 3 (by decide) (by decide) (by decide) (by decide))).add
    (hp 2 6 (by decide) (by decide) (by decide) (by decide))).add
    (hp 4 3 (by decide) (by decide) (by decide) (by decide))).add
    (hp 4 6 (by decide) (by decide) (by decide) (by decide))).add
    (hp 3 6 (by decide) (by decide) (by decide) (by decide))
  exact h

#print axioms smallCyclotomicPairError_isBigO
end AiMath.Littlewood
