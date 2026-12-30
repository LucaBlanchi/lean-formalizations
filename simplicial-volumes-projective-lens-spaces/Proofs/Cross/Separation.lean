module

public import Proofs.Cross.RationalPair
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-! A single product exhibiting both strict inequalities at each prime. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open Filter

lemma large_factor (p : ℕ) [Fact p.Prime] :
    ∃ k : ℕ, 0 < k ∧ rationalBound p k < 2^k := by
  let c : ℝ := p * (15*Real.logb 2 p+1)
  have hc : 0 ≤ c := by
    have := zero_le_one.trans (log_prime p)
    unfold c;positivity
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).const_mul
    (c*6^3)
  rw [mul_zero] at t
  obtain ⟨k,g,h⟩ := ((t.eventually (gt_mem_nhds zero_lt_one)).and (eventually_gt_atTop 0)).exists
  change c*6^3*((k:ℝ)^3/2^k) < 1 at g
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,mul_assoc,←mul_pow] at g
  refine ⟨k,h,lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc) g⟩
  have l : (pairDim k 1).choose 3 ≤ (6*k)^3 := by
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by unfold pairDim;omega) _)
  exact_mod_cast l

lemma example_pair (p : ℕ) [Fact p.Prime] :
    ∃ k a : ℕ, 0 < k ∧ 0 < a ∧ PairGap p k a := by
  obtain ⟨k,h,e⟩ := large_factor p
  obtain ⟨a,t,g⟩ := ex_gap p k
  refine ⟨k,a,h,t,⟨_,ex_basis p k t⟩,fun z u => ⟨?_,g⟩⟩
  have q : (2:ℝ)^k ≤ exSupport (ZMod p) p k a := by exact_mod_cast ex_lower p k t
  exact (ex_rational p k t u).trans_lt (e.trans_le q)

end CyclicBar.Geo
