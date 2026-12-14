module

public import AiMath.QuantumConvolutionBasics
public import AiMath.QuantumQueryBatchHadamard

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

/-- The sign of a parity selected by an address table. -/
def addressedSign {m k : ℕ} (table : Cube m → Finset (Fin k))
    (x : Cube m × Cube k) : ℝ := walsh (table x.1) x.2

/-- Product-coordinate Fourier coefficients, with normalized counting measure. -/
noncomputable def addressedFourier {m k : ℕ} (table : Cube m → Finset (Fin k))
    (T : Finset (Fin m)) (S : Finset (Fin k)) : ℝ :=
  ((2:ℝ)^m)⁻¹*((2:ℝ)^k)⁻¹ * ∑ a : Cube m, ∑ y : Cube k,
    addressedSign table (a,y)*walsh T a*walsh S y

@[simp] theorem addressedSign_sq {m k : ℕ} (table : Cube m → Finset (Fin k))
    (x : Cube m × Cube k) : addressedSign table x * addressedSign table x = 1 :=
  walsh_sq _ _

/-- Repeated parity sets contribute additively to the coefficient. -/
theorem addressedFourier_sum {m k : ℕ} (table : Cube m → Finset (Fin k))
    (T : Finset (Fin m)) (S : Finset (Fin k)) :
    addressedFourier table T S = ((2:ℝ)^m)⁻¹ * ∑ a : Cube m,
      if table a = S then walsh T a else 0 := by
  have hz : (2:ℝ)^k ≠ 0 := by positivity
  unfold addressedFourier addressedSign
  have hh (a : Cube m) :
      (∑ y : Cube k, walsh (table a) y*walsh T a*walsh S y) =
        (if table a = S then (2:ℝ)^k else 0)*walsh T a := by
    rw [← walsh_orthogonality (table a) S, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [hh]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [hz]

/-- An injective address table gives exactly one nonzero summand. -/
theorem addressedFourier_at_table {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (T : Finset (Fin m)) (a : Cube m) :
    addressedFourier table T (table a) = ((2:ℝ)^m)⁻¹*walsh T a := by
  rw [addressedFourier_sum]
  simp only [hinj.eq_iff]
  simp

theorem addressedFourier_off_table {m k : ℕ} (table : Cube m → Finset (Fin k))
    (T : Finset (Fin m)) (S : Finset (Fin k)) (h : S ∉ Set.range table) :
    addressedFourier table T S = 0 := by
  rw [addressedFourier_sum]
  have hh (a : Cube m) : table a ≠ S := fun ha => h ⟨a,ha⟩
  simp [hh]

/-- The coefficient squares are independent of the address frequency. -/
theorem addressedFourier_sq {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (T : Finset (Fin m)) (S : Finset (Fin k)) :
    (addressedFourier table T S)^2 = if S ∈ Set.range table then ((2:ℝ)^m)⁻¹^2 else 0 := by
  by_cases h : S ∈ Set.range table
  · obtain ⟨a,rfl⟩ := h
    rw [addressedFourier_at_table table hinj,ite_eq_left (Set.mem_range_self a),mul_pow]
    have hw := walsh_sq T a
    nlinarith
  · rw [addressedFourier_off_table table T S h,ite_eq_right h]
    norm_num

end AiMath.Quantum
