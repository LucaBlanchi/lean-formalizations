module

public import AiMath.QuantumAddressedCoordinates

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
attribute [local instance] Classical.propDecidable

/-- The actual Fourier index set splits into address and data indices. -/
noncomputable def addressedFrequencyEquiv (m k : ℕ) :
    Finset (Fin m) × Finset (Fin k) ≃ Finset (Fin (m+k)) where
  toFun p := addressedFrequency p.1 p.2
  invFun W := (Finset.univ.filter (fun i => Fin.castAdd k i ∈ W),
    Finset.univ.filter (fun i => Fin.natAdd m i ∈ W))
  left_inv p := by
    apply Prod.ext <;> ext i <;> simp
  right_inv W := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem addressedFrequency_symmDiff {m k : ℕ} (T U : Finset (Fin m))
    (S V : Finset (Fin k)) :
    addressedFrequency T S ∆ addressedFrequency U V = addressedFrequency (T ∆ U) (S ∆ V) := by
  ext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Finset.mem_symmDiff]

/-- Exact entries of the Fourier-squared convolution matrix. -/
theorem addressed_matrix_sq {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (T U : Finset (Fin m)) (S V : Finset (Fin k)) :
    (signFourierMatrix (addressedTotalSign table) (addressedFrequency T S)
      (addressedFrequency U V))^2 =
      if S ∆ V ∈ Set.range table then ((2:ℝ)^m)⁻¹^2 else 0 := by
  rw [signFourierMatrix_entry,addressedFrequency_symmDiff,fourier_addressedTotalSign,
    addressedFourier_sq table hinj]

/-- Swapping by a fixed Fourier index is a permutation of all data indices. -/
def addressedDataShift {k : ℕ} (S : Finset (Fin k)) :
    Equiv.Perm (Finset (Fin k)) where
  toFun V := S ∆ V
  invFun V := S ∆ V
  left_inv V := by simp
  right_inv V := by simp

/-- Reindex the empirical support without an implicit multiplicity factor. -/
theorem addressed_table_sum {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (g : Finset (Fin k) → ℝ) :
    (∑ V : Finset (Fin k), if V ∈ Set.range table then g V else 0) =
      ∑ a : Cube m, g (table a) := by
  have he : Set.range table = ↑(Finset.univ.image table) := by ext V; simp
  simp only [he,Finset.mem_coe]
  rw [← Finset.sum_filter]
  simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using
    (Finset.sum_image (f:=g) (g:=table) (s:=Finset.univ) (fun _ _ _ _ h => hinj h))

/-- K averages address frequencies and convolves data frequencies with the
empirical law of the selected subsets. -/
theorem addressed_matrix_action {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (h : Finset (Fin m) × Finset (Fin k) → ℝ)
    (T : Finset (Fin m)) (S : Finset (Fin k)) :
    (∑ U : Finset (Fin m), ∑ V : Finset (Fin k),
      (signFourierMatrix (addressedTotalSign table) (addressedFrequency T S)
        (addressedFrequency U V))^2 * h (U,V)) =
      ((2:ℝ)^m)⁻¹^2 * ∑ a : Cube m, ∑ U : Finset (Fin m), h (U,S ∆ table a) := by
  simp_rw [addressed_matrix_sq table hinj]
  have he (U : Finset (Fin m)) :
      (∑ V : Finset (Fin k),
        (if S ∆ V ∈ Set.range table then ((2:ℝ)^m)⁻¹^2 else 0) * h (U,V)) =
        ((2:ℝ)^m)⁻¹^2 * ∑ a : Cube m, h (U,S ∆ table a) := by
    have hh := Equiv.sum_comp (addressedDataShift S)
      (fun V => (if S ∆ V ∈ Set.range table then ((2:ℝ)^m)⁻¹^2 else 0)*h (U,V))
    rw [← hh]
    simp only [addressedDataShift,Equiv.coe_fn_mk,symmDiff_symmDiff_cancel_left]
    rw [Finset.mul_sum]
    have hp := addressed_table_sum table hinj (fun V => h (U,S ∆ V))
    rw [← Finset.mul_sum,← hp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V _
    split_ifs <;> simp_all
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_comm]

/-- The same identity summed over the original, unsplit Fourier indices. -/
theorem addressed_matrix_total_action {m k : ℕ} (table : Cube m → Finset (Fin k))
    (hinj : Function.Injective table) (h : Finset (Fin (m+k)) → ℝ)
    (T : Finset (Fin m)) (S : Finset (Fin k)) :
    (∑ W : Finset (Fin (m+k)),
      (signFourierMatrix (addressedTotalSign table) (addressedFrequency T S) W)^2*h W) =
      ((2:ℝ)^m)⁻¹^2 * ∑ a : Cube m, ∑ U : Finset (Fin m),
        h (addressedFrequency U (S ∆ table a)) := by
  have hh := Equiv.sum_comp (addressedFrequencyEquiv m k)
    (fun W => (signFourierMatrix (addressedTotalSign table) (addressedFrequency T S) W)^2*h W)
  rw [← hh,Fintype.sum_prod_type]
  exact addressed_matrix_action table hinj
    (fun p => h (addressedFrequency p.1 p.2)) T S

#print axioms addressed_matrix_total_action
end AiMath.Quantum
