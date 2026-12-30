module
public import Proofs.Raj.Gap
public import Proofs.Raj.System

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def repeatW (a : Word) : ℕ → Word
 | 0 => one
 | n+1 => prod (repeatW a n) a

lemma rep (ρ : Measure Torus) [IsProbabilityMeasure ρ] (a : Word) (p : ℕ) :
    vec ρ (repeatW a p) = p • vec ρ a ∧
    ∀ x, (repeatW a p).value x = (a.value x)^p := by
  induction p with
  | zero => simp [repeatW,vec,poly,value]
  | succ p ih =>
    simp only [vec] at *
    simp [repeatW,poly,value,ih.1,ih.2,add_smul,pow_succ]

def digit (i r : ℤ) := if 0 ≤ i then repeatW (letter r) i.natAbs
  else Word.star (repeatW (letter r) i.natAbs)

lemma dig (ρ : Measure Torus) [IsProbabilityMeasure ρ] (i r : ℤ) :
    vec ρ (digit i r) = (i:ℝ) • vec ρ (letter r) ∧
    ∀ x, (digit i r).value x = (x r:ℂ)^i := by
  obtain ⟨e,h⟩ := rep ρ (letter r) i.natAbs
  unfold digit
  split
  next hi =>
    rw [e,← Nat.cast_smul_eq_nsmul ℝ,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast hi : 0 ≤ (i:ℝ))]
    refine ⟨rfl,fun x => ?_⟩
    rw [h,← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg hi];rfl
  next hi =>
    constructor
    · change ContinuousMap.toLp 2 ρ ℂ (-_) = _
      rw [map_neg]
      unfold vec at *
      rw [e,← Nat.cast_smul_eq_nsmul ℝ,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast lt_of_not_ge hi : (i:ℝ) < 0),neg_smul,neg_neg]
    · intro x
      rw [value,ContinuousMap.star_apply,h]
      change conj ((x r:ℂ)^i.natAbs) = _
      rw [map_pow,← Circle.coe_inv_eq_conj,Circle.coe_inv,inv_pow,← zpow_natCast,
        Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hi),zpow_neg,inv_inv]

def pairW (i j r s : ℤ) := prod (digit i r) (digit j s)

lemma pair_val (ρ : Measure Torus) [IsProbabilityMeasure ρ] (i j r s : ℤ) :
    vec ρ (pairW i j r s) = (i:ℝ) • vec ρ (letter r) + (j:ℝ) • vec ρ (letter s) ∧
    ∀ x, (pairW i j r s).value x = (x r:ℂ)^i * (x s:ℂ)^j := by
  constructor
  · rw [← (dig ρ i r).1,← (dig ρ j s).1,vec,pairW,poly,map_add];rfl
  · intro x; rw [pairW,value,ContinuousMap.mul_apply,(dig ρ i r).2,(dig ρ j s).2]

lemma uniform_gap (hd : Fades ρ) (i j : ℤ) (hij : i ≠ 0 ∨ j ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ r s, (r ≠ s ∨ i+j ≠ 0) → b ≤ ‖vec ρ (pairW i j r s)‖ := by
  obtain ⟨c,hc,hc',h⟩ := gap hd
  refine ⟨Real.sqrt c,by positivity,fun r s hrs => ?_⟩
  rw [Real.sqrt_le_iff, (pair_val ρ i j r s).1]
  refine ⟨norm_nonneg _,?_⟩
  by_cases he : s = r
  · subst s
    rw [← add_smul,← Int.cast_add,norm_smul,letter_norm,mul_one,Real.norm_eq_abs,sq_abs]
    have hn : (1:ℝ) ≤ ((i+j:ℤ):ℝ)^2 := by
      exact_mod_cast (show (1:ℤ) ≤ (i+j)^2 from by
        have hne := hrs.resolve_left (not_not.mpr rfl)
        rcases lt_or_gt_of_ne hne with h|h <;> nlinarith)
    exact hc'.trans hn
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,letter_ip,norm_smul,
    norm_smul,letter_norm,letter_norm,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have low : (1:ℝ) ≤ (i:ℝ)^2+(j:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ i^2+j^2 from by
      rcases hij with h|h <;> rcases lt_or_gt_of_ne h with h|h <;> nlinarith)
  have he' := abs_le.mp (h (s-r) (sub_ne_zero.mpr he))
  rcases le_total 0 ((i:ℝ)*j) with ht|ht
  · nlinarith only [mul_le_mul_of_nonneg_left low hc.le,
      mul_nonneg (sq_nonneg ((i:ℝ)-j)) (sub_nonneg.mpr hc'),
      mul_le_mul_of_nonneg_left he'.1 ht]
  · nlinarith only [mul_le_mul_of_nonneg_left low hc.le,
      mul_nonneg (sq_nonneg ((i:ℝ)+j)) (sub_nonneg.mpr hc'),
      mul_le_mul_of_nonpos_left he'.2 ht]

end SpectralMultiplicity.Raj
