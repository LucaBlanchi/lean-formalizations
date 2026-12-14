module

public import AiMath.QuantumAddressedFourier
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
attribute [local instance] Classical.propDecidable

/-- Address bits precede data bits in the actual input cube. -/
abbrev addressedCubeEquiv (m k : ℕ) : (Cube m × Cube k) ≃ Cube (m+k) := Fin.appendEquiv m k

/-- A pair of Fourier indices, expressed in the input-coordinate order. -/
noncomputable def addressedFrequency {m k : ℕ} (T : Finset (Fin m)) (S : Finset (Fin k)) :
    Finset (Fin (m+k)) := Finset.univ.filter (Fin.addCases (fun i => i ∈ T) (fun i => i ∈ S))

@[simp] theorem addressedFrequency_left {m k : ℕ} (T : Finset (Fin m)) (S : Finset (Fin k))
    (i : Fin m) : Fin.castAdd k i ∈ addressedFrequency T S ↔ i ∈ T := by
  simp [addressedFrequency]

@[simp] theorem addressedFrequency_right {m k : ℕ} (T : Finset (Fin m)) (S : Finset (Fin k))
    (i : Fin k) : Fin.natAdd m i ∈ addressedFrequency T S ↔ i ∈ S := by
  simp [addressedFrequency]

@[simp] theorem walsh_addressedFrequency {m k : ℕ} (T : Finset (Fin m))
    (S : Finset (Fin k)) (x : Cube m × Cube k) :
    walsh (addressedFrequency T S) (addressedCubeEquiv m k x) = walsh T x.1 * walsh S x.2 := by
  simp only [walsh,Fin.prod_univ_add,addressedCubeEquiv,Fin.appendEquiv_apply,
    Fin.append_left,Fin.append_right,addressedFrequency_left,addressedFrequency_right]

/-- Boolean output selected by the address, in the actual n-bit cube. -/
noncomputable def addressedFunction {m k : ℕ} (table : Cube m → Finset (Fin k)) (x : Cube (m+k)) : Bool :=
  decide (addressedSign table ((addressedCubeEquiv m k).symm x) < 0)

/-- Real sign form, preserving the existing Fourier normalization. -/
def addressedTotalSign {m k : ℕ} (table : Cube m → Finset (Fin k)) (x : Cube (m+k)) : ℝ :=
  addressedSign table ((addressedCubeEquiv m k).symm x)

theorem addressedTotalSign_eq_bitSign {m k : ℕ} (table : Cube m → Finset (Fin k))
    (x : Cube (m+k)) : addressedTotalSign table x = bitSign (addressedFunction table x) := by
  have h := addressedSign_sq table ((addressedCubeEquiv m k).symm x)
  unfold addressedTotalSign addressedFunction bitSign
  split_ifs with he
  · simp only [decide_eq_true_eq] at he
    nlinarith
  · simp only [decide_eq_true_eq,not_lt] at he
    nlinarith

theorem fourier_addressedTotalSign {m k : ℕ} (table : Cube m → Finset (Fin k))
    (T : Finset (Fin m)) (S : Finset (Fin k)) :
    fourier (addressedTotalSign table) (addressedFrequency T S) = addressedFourier table T S := by
  unfold fourier
  have hh := Equiv.sum_comp (addressedCubeEquiv m k)
    (fun x => addressedTotalSign table x * walsh (addressedFrequency T S) x)
  rw [← hh,Fintype.sum_prod_type]
  simp only [addressedTotalSign,Equiv.symm_apply_apply,walsh_addressedFrequency]
  simp only [addressedFourier,zpow_neg,zpow_natCast,pow_add,mul_inv_rev]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro y _
    ring

end AiMath.Quantum
