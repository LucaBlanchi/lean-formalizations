module

public import Matrices.PrescribedTypeChain
public import Matrices.PrescribedInputBands
public import Matrices.AdelicAdditiveOffWeight
public import Matrices.CentralizerType
public import Matrices.PrescribedCorollary
public import Matrices.SemanticDiagonalizable

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Polynomial Filter Factors
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3200000
attribute [local instance] Factors.active_irred

theorem orbital_price_eventually (n : ℕ) (hn : 0 < n) :
    ∃ L B : ℝ, ∀ᶠ T : ℝ in atTop, ∀ {r : ℕ} (F : Factors n r) (w : Columns n r)
      (_a : F.Inputs w T), (typeCount F w T:ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤
        F.orbitalPrice w L B T := by
  obtain ⟨c,hc⟩ := input_bound n
  obtain ⟨R,hR,hband⟩ := input_chainBand n c
  let L := squareBudget n (inputDegreeBudget n) R
  refine ⟨L,R,?_⟩
  filter_upwards [hband,offWeight_chain_eventually n hR hn,eventually_ge_atTop (2:ℝ)]
    with T hb ho ht
  intro r F w a
  let C := ENNReal.ofReal (2*testRadius n T)^
    (∑ p : UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) *
      chainFactor n L R (testRadius n T) ^ countActive w
  refine F.type_from_chain w hn (by linarith) a (hc F w ht) (C:=C) (hb F w a) ?_
  intro g hg hr
  unfold C
  rw [mul_assoc]
  exact ho F w a g hg hr

/-- Uniform in the integral polynomial and in the primary partition. -/
theorem type_bound (n : ℕ) : TypeBound n :=
  typeBound_of_orbital n (orbital_price_eventually n)

theorem uniform_bound (n : ℕ) : UniformBound n := (type_bound n).uniform

theorem repeated_asymptotic {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      T^((n:ℝ)^2-2*n+2-ε) ≤ ((boxWith n T defective).card:ℝ) ∧
      (boxWith n T defective).card ≤ (boxWith n T repeated).card ∧
      ((boxWith n T repeated).card:ℝ) ≤ T^((n:ℝ)^2-2*n+2+ε) :=
  (uniform_bound n).repeated_asymptotic hn he

theorem corollary_two {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      T^((n:ℝ)^2-2*n+2-ε) ≤ ((boxWith n T notDiagonalizable).card:ℝ) ∧
      (boxWith n T notDiagonalizable).card ≤ (boxWith n T repeated).card ∧
      ((boxWith n T repeated).card:ℝ) ≤ T^((n:ℝ)^2-2*n+2+ε) :=
  (uniform_bound n).repeated_diagonalizable_asymptotic hn he

end
end Matrices.Prescribed
