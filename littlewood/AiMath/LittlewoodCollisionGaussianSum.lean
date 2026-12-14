module

public import AiMath.LittlewoodGaussianLatticeExponential

@[expose] public section

namespace AiMath.Littlewood
open MeasureTheory

/-- The spacing-two Gaussian sum used after (4.3), for both parities.
It differs from half its integral by O_ell(exp(-c_ell*m)). -/
theorem collision_gaussian_sum_exponential_error {ell : ℕ} (hell : 0<ell) :
    ∃ C c M₀ : ℝ,0<C ∧ 0<c ∧ 0<M₀ ∧ ∀ m : ℕ,M₀≤(m:ℝ) → ∀ b : Bool,
      |(∑' j : ℤ,Real.exp (-(ell:ℝ)*(2*(j:ℝ)+(if b then 1 else 0))^2/(2*(m:ℝ))))-
        Real.sqrt (2*Real.pi*(m:ℝ)/(ell:ℝ))/2|≤C*Real.exp (-c*(m:ℝ)) := by
  let K := (ell:ℝ)/2
  have hellR : (0:ℝ)<ell := by exact_mod_cast hell
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨C,c,M₀,hC,hc,hM,hbound⟩ := gaussian_lattice_exponential_error hK
  refine ⟨C,c,M₀,hC,hc,hM,?_⟩
  intro m hm b
  have hm0 : (0:ℝ)<m := lt_of_lt_of_le hM hm
  have hh := hbound (m:ℝ) hm b
  have hsum : gaussianParityTheta (K/(m:ℝ)) b=
      ∑' j : ℤ,Real.exp (-(ell:ℝ)*(2*(j:ℝ)+(if b then 1 else 0))^2/(2*(m:ℝ))) := by
    apply tsum_congr
    intro j
    congr 1
    dsimp [K]
    ring
  have hint : (∫ t : ℝ,Real.exp (-(K/(m:ℝ))*t^2))=
      Real.sqrt (2*Real.pi*(m:ℝ)/(ell:ℝ)) := by
    rw [integral_gaussian]
    congr 1
    dsimp [K]
    field_simp <;> ring
  rw [hsum,hint] at hh
  exact hh

#print axioms collision_gaussian_sum_exponential_error
end AiMath.Littlewood
