module

public import AiMath.LittlewoodWindowPrescriptions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

/-- An explicit finite exponential bound for all four-array prescriptions. -/
theorem windowPrescription_count_exp (N s : ℕ) (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
    (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤s}:ℝ) ≤
      Real.exp (4096*y*(N+1)-(s:ℝ)*Real.log y) := by
  have h := windowPrescription_count N s y hy hy1
  have hp : (1+4096*y)^(N+1)≤Real.exp (4096*y*(N+1)) := by
    calc
      _ ≤ (Real.exp (4096*y))^(N+1) := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp (4096*y)) (N+1)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hypow : y^s=Real.exp ((s:ℝ)*Real.log y) := by
    rw [Real.exp_nat_mul,Real.exp_log hy]
  calc
    _ ≤ (1+4096*y)^(N+1)/y^s := (le_div_iff₀ (pow_pos hy s)).mpr h
    _ ≤ Real.exp (4096*y*(N+1))/y^s := div_le_div_of_nonneg_right hp (pow_nonneg hy.le s)
    _ = _ := by rw [hypow,← Real.exp_sub]

/-- The entropy cost of the complete finite prescription space tends to zero
with its allowed support density. This avoids needing the sharper single-Q
prescription count in the manuscript for the qualitative exponential theorem. -/
theorem windowPrescription_subexponential_density (ε : ℝ) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ (N s : ℕ), 1≤N → (s:ℝ)≤η*N →
      (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤s}:ℝ) ≤
        Real.exp (ε*N) := by
  let y : ℝ := min (1/2) (ε/16384)
  have hy : 0<y := lt_min (by norm_num) (by positivity)
  have hyhalf : y≤1/2 := min_le_left _ _
  have hyle : y≤1 := hyhalf.trans (by norm_num)
  have hyε : 4096*y≤ε/4 := by have hm := min_le_right (1/2:ℝ) (ε/16384); dsimp [y]; nlinarith
  let L : ℝ := -Real.log y
  have hL : 0≤L := neg_nonneg.mpr (Real.log_nonpos hy.le hyle)
  let η : ℝ := ε/(4*(L+1))
  have hden : 0<4*(L+1) := by positivity
  have hη : 0<η := div_pos hε hden
  have hηeq : η*(4*(L+1))=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  have hηL : η*L≤ε/4 := by nlinarith
  refine ⟨η,hη,?_⟩
  intro N s hN hs
  apply (windowPrescription_count_exp N s y hy hyle).trans
  apply Real.exp_le_exp.mpr
  have hNreal : (1:ℝ)≤N := by exact_mod_cast hN
  have hNs : 0≤(N:ℝ) := Nat.cast_nonneg N
  have hmain := mul_le_mul_of_nonneg_right hyε (show 0≤(N:ℝ)+1 by positivity)
  have htail := mul_le_mul_of_nonneg_right hs hL
  have hsmall := mul_le_mul_of_nonneg_right hηL hNs
  dsimp only [L] at htail hsmall
  nlinarith

#print axioms windowPrescription_subexponential_density
end AiMath.Littlewood
