module

public import Proofs.PairBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem pair_swap (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) :
    pairCost B b j i = pairCost B b i j := by
  rw [pairCost,pairCost,conj_flip (leverage_star B b) i j,
    conj_flip (leverage2_star B b) i j,Complex.norm_conj,Complex.norm_conj]

def pay (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) :=
  pairCost B b i j * strength B i / hole B b i

theorem pay_nonneg (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι) (hi : b i = true) :
    0 ≤ pay B b i j := by
  unfold pay pairCost
  have ha := (hole_range B b i hi).1
  have hb : 0 < strength B i := lt_of_lt_of_le zero_lt_one (strength_ge _ _)
  positivity

theorem pay_sum (B : Matrix κ ι ℂ) (S : Finset ι) (i : ι) (hi : i∈S) :
    ∑ j ∈ S.erase i, pay B (bitsOf S) i j ≤ 3 * strength B i := by
  simp only [pay,←Finset.sum_div,←Finset.sum_mul]
  rw [div_le_iff₀ (hole_range B _ i (bits_mem hi)).1]
  refine (mul_le_mul_of_nonneg_right (pair_budget B S i hi)
    (zero_le_one.trans (strength_ge _ _))).trans ?_
  exact le_of_eq (by ring)

theorem from_pair (B : Matrix κ ι ℂ) (b : Bits ι) (i j : ι)
    (hi : b i = true) (hj : b j = true) (hne : i≠j)
    {x : ℝ} (h : |x| *(hole B b j * hole B (update b j false) i) ≤ pairCost B b i j) :
    |x| ≤ pay B b i j + pay B b j i := by
  have half (k l : ι) (hk : b k = true) (hl : b l = true) (hne : k≠l)
      (hc : hole B b k ≤ hole B b l)
      (he : |x| *(hole B b l * hole B (update b l false) k) ≤ pairCost B b k l) :
      |x| ≤ pay B b k l := by
    have ha := (hole_range B b k hk).1
    have hb := hole_weight B (update b l false) k (by rw [update_of_ne hne,hk])
    rw [pay,le_div_iff₀ ha]
    calc
      _ ≤ |x| * hole B b l := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ ≤ |x| * hole B b l * (hole B (update b l false) k * strength B k) :=
        le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (hole_range B _ _ hl).1.le) hb
      _ = |x| *(hole B b l * hole B (update b l false) k)*strength B k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (zero_le_one.trans (strength_ge _ _))
  rcases le_total (hole B b i) (hole B b j) with hh|hh
  · exact (half i j hi hj hne hh h).trans (le_add_of_nonneg_right (pay_nonneg _ _ _ _ hj))
  apply le_add_of_nonneg_of_le (pay_nonneg _ _ _ _ hi)
  apply half j i hj hi hne.symm hh
  rw [hole_step B b j i hi,mul_comm (hole B b i),conj_flip (leverage_star B b) i j,
    Complex.norm_conj,←hole_step B b i j hj,pair_swap B b i j]
  exact h

omit [Fintype ι] in
theorem erase_bits (S : Finset ι) (i : ι) :
    bitsOf (S.erase i) = update (bitsOf S) i false := by
  funext j
  by_cases h : j=i
  · subst j;simp [bitsOf]
  simp [bitsOf,h]

omit [Fintype ι] in
theorem pairs_swap (S : Finset ι) (p : ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, p j i = ∑ i ∈ S, ∑ j ∈ S.erase i, p i j := by
  have hh (i : ι) : S.erase i = S.filter (·≠i) := by ext j;simp [and_comm]
  simp only [hh,Finset.sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i=j <;> simp [h,eq_comm]

end ManovaMoments
