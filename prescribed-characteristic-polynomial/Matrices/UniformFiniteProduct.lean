module

public import Matrices.AdelicAdditiveNormSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Matrices
open Real Finset

 theorem product_one_sub_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1/2) :
    exp (-2 * ∑ i ∈ S, f i) ≤ ∏ i ∈ S, (1-f i) := by
  have hpos : ∀ i ∈ S, 0 < 1-f i := by intro i hi;linarith [(hf i hi).2]
  apply (log_le_log_iff (exp_pos _) (prod_pos hpos)).mp
  rw [log_exp,log_prod (fun i hi => (hpos i hi).ne')]
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h0 := (hf i hi).1
  have h1 := (hf i hi).2
  have hp := hpos i hi
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have hm : 0 ≤ f i * (1-2*f i) := mul_nonneg h0 (by linarith)
  have he : (1-f i)⁻¹ ≤ 1+2*f i := (inv_le_iff_one_le_mul₀ hp).mpr (by nlinarith)
  linarith

end Matrices
