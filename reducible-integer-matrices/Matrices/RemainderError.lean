module

public import Matrices.LargeSplits
public import Matrices.QuadraticUpper

@[expose] public section


namespace Matrices

open Filter Finset Real

/-- Uniform estimate for cyclic primary matrices in dimension n+1. -/
def CyclicUpper (n : ℕ) (b : Body) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ m ∈ Icc 2 ((n+1)/2),
    (cyclicCount n m b T : ℝ) ≤ C * T^((n+1)^2+3-2*(n+1)) * log T

/-- §4. The primary exceptional set, summed over all possible multiplicities. -/
theorem PatternUpper.primaryError {n : ℕ} {b : Body} (h : PatternUpper (n+1) b)
    (hc : CyclicUpper n b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (↑(∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T)) : ℝ) ≤
        C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨A,hA,hdef⟩ := h.defect
  obtain ⟨B,hB,hcyc⟩ := hc
  refine ⟨((Icc 2 ((n+1)/2)).card : ℝ) * (A+B), by positivity, ?_⟩
  filter_upwards [hdef,hcyc] with T hd hcy
  rw [Nat.cast_sum, mul_assoc, mul_assoc, ← mul_assoc (A+B), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro m hm
  rw [Nat.cast_add, add_mul, add_mul]
  exact add_le_add (hd m) (hcy m hm)

/-- §4. The quadratic split gives the upper bound up to the primary
and higher-degree contributions, both smaller by one power of T. -/
theorem PatternUpper.remainderError {n : ℕ} {b : Body} (h : PatternUpper (n+1) b)
    (hn : 4 ≤ n+1) (hc : CyclicUpper n b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (↑(reducibleCount (n+1) b T - eigenvalueCount (n+1) b T) : ℝ) ≤
        (patternCount (n+1) ![2,n+1-2] b T false : ℝ) +
          C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨A,hA,hlarge⟩ := h.largeSplits hn
  obtain ⟨B,hB,hprim⟩ := h.primaryError hc
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  filter_upwards [hlarge,hprim] with T hl hp
  have H := Nat.cast_le (α := ℝ) |>.mpr (quadratic_upper n (by omega) b T)
  rw [Nat.cast_add, Nat.cast_add, add_assoc] at H
  refine H.trans ?_
  rw [add_mul, add_mul]
  exact add_le_add le_rfl (add_le_add hl hp)

end Matrices
