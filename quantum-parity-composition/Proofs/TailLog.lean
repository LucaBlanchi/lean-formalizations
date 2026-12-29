module
public import Proofs.TailBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Logarithmic bounds for the strict binomial tail. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real

variable {n : ℕ}

theorem log_tail (a : n ≤ 2*q) (b : q < n) :
    0 < tail n q ∧
    (2*(q:ℝ)-n)^2/(4*(q+1))-log (n+1:ℝ) ≤ -log (tail n q) ∧
    -log (tail n q) ≤ (2*(q:ℝ)-n+2)^2/(4*(n-q))+ log (n+1:ℝ) := by
  obtain ⟨l,u⟩ := telescope (show n/2 ≤ q+1 by omega) le_rfl b
  let c := n.choose (n/2)
  let d := n.choose (q+1)
  let z := #{s : Finset (Fin n) | q < #s}
  have e : (0:ℝ) < d := by unfold d;exact_mod_cast Nat.choose_pos b
  have p : (d:ℝ) ≤ z := by exact_mod_cast (tail_counts a).1
  have s : (z:ℝ) ≤ (n+1:ℝ)*d := by exact_mod_cast (tail_counts a).2
  have r : 2^n ≤ (n+1:ℝ)*c := by exact_mod_cast middle_count n
  have k : (c:ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have f : (0:ℝ) < c := by unfold c;exact_mod_cast Nat.choose_pos (by omega)
  have t := e.trans_le p
  have h₁ := Real.log_le_log e p
  have h₂ := Real.log_le_log t s
  have h₃ := Real.log_le_log (by positivity) r
  have h₄ := Real.log_le_log f k
  rw [log_mul (by positivity) e.ne'] at h₂
  rw [log_mul (by positivity) f.ne'] at h₃
  change 0 < (z:ℝ)/2^n ∧ _
  refine ⟨by positivity,?_⟩
  unfold tail
  rw [Real.log_div t.ne' (by positivity)]
  have w : (n:ℝ) ≤ 2*q := by exact_mod_cast a
  have j : ((2*((n/2:ℕ):ℝ)-n)^2) ≤ 1 := by
    have r : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have h : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    nlinarith
  have y : (0:ℝ) < n-q := sub_pos.mpr (by exact_mod_cast b)
  rw [Nat.cast_add,Nat.cast_one] at l u
  unfold c d z at *
  constructor
  · have g : (2*(q:ℝ)-n)^2/(4*(q+1)) ≤ log (n.choose (n/2))-log (n.choose (q+1)) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [u,j,w]
    linarith
  have g : log (n.choose (n/2))-log (n.choose (q+1)) ≤ (2*(q:ℝ)-n+2)^2/(4*(n-q)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [l,sq_nonneg (2*((n/2:ℕ):ℝ)-n)]
  linarith

end Code
end ParityComposition
