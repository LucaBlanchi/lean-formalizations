module
public import Proofs.Expansion
public import Mathlib.Data.ZMod.Basic
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


def center {p : ℕ} (x : ZMod p) : ℝ := if x = 0 then -1 else variance p
def elem (p : ℕ) (A : Finset ℕ) (x : ZMod p) := if p ∈ A then center x else 1
def term (p : ℕ) (z : Two) (x : ZMod p) := elem p z.1 x * elem p z.2 x
def active (p : ℕ) (z : Two) : Prop := p ∈ z.1 ∨ p ∈ z.2

theorem inactive (h : ¬active p (A,B)) (x : ZMod p) :
    term p (A,B) x = 1 ∧ same p A B = 1 := by
  simp only [active,not_or] at h
  simp [term,elem,same,h.1,h.2]

theorem var_small (h : Nat.Prime p) : variance p ≤ 1 := by
  have u : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  exact inv_le_one_of_one_le₀ (by linarith : 1 ≤ (p:ℝ)-1)

theorem center_bound (h : Nat.Prime p) (x : ZMod p) : |center x| ≤ 1 := by
  unfold center
  split
  · norm_num
  rw [abs_of_pos (variance_pos h)]
  exact var_small h

theorem term_bound (h : Nat.Prime p) (z : Two) (x : ZMod p) : |term p z x| ≤ 1 := by
  rw [term,abs_mul]
  have e (a) : |elem p a x| ≤ 1 := by unfold elem; split; exact center_bound h _; simp
  simpa only [one_mul] using mul_le_mul (e z.1) (e z.2) (abs_nonneg _) zero_le_one

theorem term_better (h : Nat.Prime p) {z : Two} (a : active p z) (x : ZMod p) :
    |term p z x| ≤ |center x| := by
  rw [term,abs_mul]
  unfold elem
  split_ifs with b c d
  · exact mul_le_of_le_one_right (abs_nonneg _) (center_bound h x)
  · simp
  · simp
  · exact False.elim (a.elim b d)

variable [Fact p.Prime]

theorem mean_fn (f : ℝ → ℝ) :
    𝔼 x : ZMod p, f (center x) =
      (f (-1) + ((p:ℝ)-1)*f (variance p))/p := by
  have e (x : ZMod p) : f (center x) = f (variance p) +
      (if x = 0 then f (-1) - f (variance p) else 0) := by
    by_cases h : x = 0 <;> simp [center,h]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [e,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Fintype.sum_ite_eq']
  ring

theorem abs_mean : 𝔼 x : ZMod p, |center x| = 2/(p:ℝ) := by
  have h : Nat.Prime p := Fact.out
  have k : (1:ℝ) < p := by exact_mod_cast h.one_lt
  rw [mean_fn (fun x => |x|),abs_of_pos (variance_pos h),variance,mul_inv_cancel₀ (by linarith)]
  norm_num

theorem local_mean (A B : Finset ℕ) :
    𝔼 x : ZMod p, term p (A,B) x = same p A B := by
  have h : Nat.Prime p := Fact.out
  have k : (1:ℝ) < p := by exact_mod_cast h.one_lt
  have k' : (0:ℝ) < p := by linarith
  have k'' : (p:ℝ)-1 ≠ 0 := by linarith
  have u : 𝔼 x : ZMod p, center x = 0 := by
    rw [mean_fn (fun x => x),variance,mul_inv_cancel₀ k'']; simp
  have v : 𝔼 x : ZMod p, center x * center x = variance p := by
    rw [mean_fn (fun x => x*x),variance]
    field_simp
    ring
  by_cases a : p ∈ A <;> by_cases b : p ∈ B <;> simp [term,elem,same,a,b,u,v]

end SimplexRemoval.Sieve
