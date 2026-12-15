module

public import Matrices.GraphLift

@[expose] public section


namespace Matrices
open Module Submodule

variable {n l k : ℕ} (W : Submodule ℚ (Fin n → ℚ))
    (b : Basis (Fin (l+1) ⊕ Fin (k+1)) ℝ (euclideanSpan W)ᗮ)
    {a : Fin (l+1) → ℝ} {d : Fin (k+1) → ℝ}
    (Q : ℕ)

/-- The weighted mass of the rational extensions in one step of the flag. -/
theorem graphLift_mass {R : ℝ} (ha : ∀ i, 0 < a i) (hd : ∀ j, 0 < d j)
    (hR : 0 < R) (hu : ∀ i, ‖b (.inl i)‖ ≤ R * a i)
    (hv : ∀ j, ‖b (.inr j)‖ ≤ R * d j) (hc : ∀ i j, a i ≤ R * d j)
    (hvol : (∏ i, a i) * (∏ j, d j) = (rationalHeight W)⁻¹)
    (hm : ∀ i, b i ∈ projectedLattice W) :
    Real.log (Q+1) / 2 ≤
      graphFactor l k R ^ (l+k+2) * rationalHeight W ^ (l+1) *
        ∑ p : GraphFamily a d Q, 1 / rationalHeight (graphLift W b p)^(l+k+2) := by
  let D := rationalHeight W * graphFactor l k R * (∏ j, d j)
  have hD : 0 < D := mul_pos
    (mul_pos (rationalHeight_pos W) (by unfold graphFactor; positivity))
    (Finset.prod_pos fun i _ => hd i)
  have hsum : (∑ p : GraphFamily a d Q, 1 / (p.1.val : ℝ)^(l+k+2)) ≤
      D^(l+k+2) * ∑ p : GraphFamily a d Q, 1 / rationalHeight (graphLift W b p)^(l+k+2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have hq : (0 : ℝ) < p.1.val := Nat.cast_pos.mpr (Finset.mem_Icc.mp p.1.property).1
    have hp := graphLift_height W b hm p ha hd hR.le hu hv hc
    have he := one_div_le_one_div_of_le (pow_pos (rationalHeight_pos _) (l+k+2))
      (pow_le_pow_left₀ (rationalHeight_pos _).le hp _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_pos hD _).le)
    change _ ≤ D ^ (l+k+2) * (1 / (D * (p.1.val : ℝ))^(l+k+2))
    rw [mul_pow D (p.1.val : ℝ)]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_pos hD _).ne']
  have hp := (graphFamily_log_lower a d Q ha hd hvol).trans hsum
  rw [show l+1+(k+1) = l+k+2 by omega] at hp
  have hh : D^(l+k+2) = ((∏ j, d j)^(l+k+2) * rationalHeight W^(k+1)) *
      (graphFactor l k R^(l+k+2) * rationalHeight W^(l+1)) := by
    unfold D
    rw [mul_pow, mul_pow, show rationalHeight W^(l+k+2) =
      rationalHeight W^(l+1) * rationalHeight W^(k+1) by rw [← pow_add]; congr 1; omega]
    ring
  rw [hh, mul_assoc ((∏ j, d j)^(l+k+2) * rationalHeight W^(k+1))] at hp
  exact le_of_mul_le_mul_left hp (mul_pos
    (pow_pos (Finset.prod_pos fun j _ => hd j) _) (pow_pos (rationalHeight_pos W) _))

end Matrices
