module

public import Matrices.FlagNumericBound
public import Matrices.TupleBoxDecay

@[expose] public section


namespace Matrices
open Matrix Real Finset
open scoped ENNReal
noncomputable section

variable {n : ℕ}

theorem diagonal_width_product (t : Fin n → ℝ) (D T : ℝ) :
    (∏ i, ∏ j, D * T * (exp (t j) / exp (t i))) = D ^ (n^2) * T ^ (n^2) := by
  have hn : (∏ i, exp (t i)) ≠ 0 := (prod_pos fun i _ => exp_pos _).ne'
  simp only [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow, ← pow_mul, ← sq, div_self (pow_ne_zero n hn), mul_one]

theorem diagonal_sieve_data (t : Fin (n+1) → ℝ)
    (u : UpperPair (n+1) → ℝ) (hu : ∀ p, |u p| ≤ 1/2)
    (hg : ∀ i j : Fin (n+1), i.val+1=j.val → sqrt 3/2*exp (t i) ≤ exp (t j))
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let R := diagonal (exp ∘ t) * unitUpper u
    localDensity t ≤ ENNReal.ofReal ((2:ℝ)^n) ^ ((n+1)^2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates n t).2) ∧
    ∀ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      frob (R * B.map (Int.cast : ℤ → ℝ) * R⁻¹) ≤ c*T → ∀ i j,
      |(B i j : ℝ)| ≤ entryFactor (n+1) (2^n) c * T * (exp (t j) / exp (t i)) := by
  intro R
  let a := exp ∘ t
  have ha (i) : 0 < a i := exp_pos _
  have h := unitUpper_reduced_frame ha hu (fun i j e => hg i j e.symm)
  have hgap (i j : Fin (n+1)) (hij : i ≤ j) : a i / a j ≤ (2:ℝ)^n := by
    have hu' := h.norm_w_le hij
    simp only [numericW_norm ha] at hu'
    exact (div_le_iff₀ (ha j)).mpr (hu'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (ha j).le))
  constructor
  · have hm : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have h1 := gap_product_le_adjacent hT hm ha (fun i j h => hgap i j h.le)
    have h2 : (∏ i, ∏ j with i < j, a i / a j) ≤
        (∏ i, ∏ j with i < j, max T⁻¹ (a i / a j)) := by
      exact prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => (div_pos (ha i) (ha j)).le)
        (fun i _ => prod_le_prod₀ (fun j _ => (div_pos (ha i) (ha j)).le)
          (fun _ _ => le_max_right _ _))
    have hh := ENNReal.ofReal_le_ofReal (h2.trans h1)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at hh
    simpa only [localDensity, gapWeight, gapCoordinates_gap, neg_sub, exp_sub, a,
      Function.comp_apply] using hh
  · intro B hB
    let U := unitUpper u
    obtain ⟨V,hv,hUV,hVU⟩ := unit_triangular_inverse (U := U) h.diag h.lower
    have he : R⁻¹ = V * diagonal (fun k => (a k)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      change diagonal a * U * _ = _
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ U, hUV, Matrix.mul_one,
        diagonal_mul_diagonal]
      simp [(ha _).ne']
    rw [he] at hB
    have hb (i j) : |U i j| ≤ 1 := by
      rcases lt_trichotomy i j with hij|rfl|hji
      · exact (h.upper _ _ hij).trans (by norm_num)
      · rw [show U i i = 1 from h.diag i, abs_one]
      · rw [show U i j = 0 from h.lower _ _ hji, abs_zero]; exact zero_le_one
    apply conjugate_box a ha (by positivity) hc.le (zero_le_one.trans hT) hgap
      (B := B.map (Int.cast : ℤ → ℝ)) (U := U) (V := V)
      (fun {_ _} hlt => h.lower _ _ hlt) (fun {_ _} hlt => hv _ _ hlt) h.diag hb hUV hVU
    intro i j
    simpa only [R, a, U, Matrix.mul_assoc] using (frob_entry _ i j).trans hB

end
end Matrices
