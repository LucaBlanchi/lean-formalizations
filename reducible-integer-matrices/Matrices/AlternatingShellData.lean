module

public import Matrices.AlternatingShellCount
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace Matrices
open Matrix Module Submodule Finset
noncomputable section
variable {n r : ℕ}

def AltAdmissible (t : ℕ) (m : Fin r → ℕ) := ∀ i, m i + m i.rev ≤ t

theorem altAdmissible_of_det {Z : IntSquare r} (hd : Z.det ≠ 0)
    {t : ℕ} {m : Fin r → ℕ} (hm : Monotone m)
    (hz : ∀ i j, Z i j ≠ 0 → m i + m j ≤ t) : AltAdmissible t m := by
  rw [Matrix.det_apply] at hd
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hn (i) : Z (σ i) i ≠ 0 := by
    intro he
    exact hσ (by rw [Finset.prod_eq_zero (f := fun j => Z (σ j) j) (Finset.mem_univ i) he,smul_zero])
  intro i
  by_contra! h
  have hh : (Ici i).card ≤ (Iio i.rev).card := by
    apply Finset.card_le_card_of_injOn σ _ σ.injective.injOn
    intro j hj
    apply mem_Iio.mpr
    by_contra! h'
    have h₁ := hm (mem_Ici.mp hj)
    have h₂ := hm h'
    have h₃ := hz _ _ (hn j)
    omega
  rw [Fin.card_Ici,Fin.card_Iio,Fin.val_rev] at hh
  omega

def altBudget (n r : ℕ) (T : ℝ) := alternatingShell (alternatingLoss n r ^ 2 * T)

def altPlace (A : IntSquare n) (hr : finrank ℚ (alternatingSupport A) = r) : AltSpace n r :=
  ⟨_,hr⟩

theorem altPlace_factor {A : IntSquare n} (ha : AlternatingMatrix A)
    (hr : finrank ℚ (alternatingSupport A) = r)
    {T : ℝ} (ht : 0 ≤ T) (hA : IntEntryBound T A) :
    let P := altPlace A hr
    AltAdmissible (altBudget n r T) P.shell ∧
    ∃ Z : IntSquare r, AlternatingMatrix Z ∧ A = P.basis.B * Z * P.basis.Bᵀ ∧
      ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(altBudget n r T-(P.shell i+P.shell j)) := by
  let P := altPlace A hr
  obtain ⟨Z,hz,hd,hf,hb⟩ := alternating_factor ha hr P.basis ht hA
  have h (i j) : |(Z i j : ℝ)| * 2^(P.shell i + P.shell j) ≤ alternatingLoss n r ^ 2 * T := by
    rw [pow_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hb i j)
    exact mul_le_mul (alternatingShell_le (P.basis.low i)) (alternatingShell_le (P.basis.low j))
      (by positivity) (zero_le_one.trans (P.basis.low i))
  refine ⟨altAdmissible_of_det hd P.shell_mono ?_,Z,hz,hf,?_⟩
  · intro i j hij
    apply alternatingShell_ge
    have hh : 1 ≤ |(Z i j : ℝ)| := by exact_mod_cast Int.one_le_abs hij
    exact (le_mul_of_one_le_left (by positivity) hh).trans (h i j)
  · intro i j
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^(P.shell i + P.shell j) by positivity)
    refine (h i j).trans ((alternatingShell_lt _).le.trans ?_)
    rw [mul_assoc, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_right₀ (by norm_num)
    change altBudget n r T ≤ altBudget n r T - (P.shell i + P.shell j) + _
    omega

end
end Matrices
