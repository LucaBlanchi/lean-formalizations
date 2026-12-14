module

public import AiMath.QuantumAddressedCoordinates
public import AiMath.QuantumConvolutionAutocorrelation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

/-- Translation on a nonzero address changes the selected parity set. -/
theorem addressed_translate_ne {m : ℕ} (a z : Cube m) (hz : z ≠ fun _ => false) :
    cubeTranslate z a ≠ a := by
  intro h
  apply hz
  funext i
  have hi := congrFun h i
  cases ha : a i <;> cases hzi : z i <;> simp [cubeTranslate,ha,hzi] at hi ⊢

/-- The nonzero-address derivatives of a collision-free table are balanced. -/
theorem addressed_derivative_sum {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (za : Cube m) (zy : Cube k) (a : Cube m) :
    (∑ y : Cube k, addressedSign table (a,y) *
      addressedSign table (cubeTranslate za a,cubeTranslate zy y)) =
      if za = (fun _ => false) then (2:ℝ)^k * walsh (table a) zy else 0 := by
  unfold addressedSign
  simp only [walsh_cubeTranslate]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,walsh_orthogonality]
  by_cases hz : za = fun _ => false
  · subst za
    have he : cubeTranslate (fun _ => false) a = a := by
      funext i
      change xor (a i) false = a i
      cases a i <;> rfl
    rw [he]
    simp
  · have hne : table a ≠ table (cubeTranslate za a) := fun h =>
      addressed_translate_ne a za hz (hinj h).symm
    simp [hz,hne]

@[simp] theorem addressedCubeEquiv_translate {m k : ℕ} (z x : Cube m × Cube k) :
    cubeTranslate (addressedCubeEquiv m k z) (addressedCubeEquiv m k x) =
      addressedCubeEquiv m k (cubeTranslate z.1 x.1,cubeTranslate z.2 x.2) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [addressedCubeEquiv,Fin.appendEquiv,cubeTranslate]

/-- The autocorrelation is the empirical character average on the data
cube, and vanishes for a nonzero address translation. -/
theorem addressed_autocorrelation {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (za : Cube m) (zy : Cube k) :
    realAutocorrelation (addressedTotalSign table) (addressedCubeEquiv m k (za,zy)) =
      if za = (fun _ => false) then ((2:ℝ)^m)⁻¹ * ∑ a : Cube m, walsh (table a) zy else 0 := by
  unfold realAutocorrelation
  have hh := Equiv.sum_comp (addressedCubeEquiv m k)
    (fun x => addressedTotalSign table x * addressedTotalSign table
      (cubeTranslate (addressedCubeEquiv m k (za,zy)) x))
  rw [← hh,Fintype.sum_prod_type]
  simp only [addressedTotalSign,Equiv.symm_apply_apply,addressedCubeEquiv_translate]
  simp_rw [addressed_derivative_sum table hinj]
  split_ifs with hz
  · simp only [pow_add,
      ← Finset.mul_sum]
    field_simp
  · simp

end AiMath.Quantum
