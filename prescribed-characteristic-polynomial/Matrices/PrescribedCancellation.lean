module

public import Matrices.PrescribedArchIntegral
public import Matrices.PrescribedFinite
public import Matrices.AdelicAdditiveArch

@[expose] public section

namespace Matrices.Prescribed
open NumberField Polynomial Module LocalOrder
open scoped ENNReal NNReal
noncomputable section

variable {p : ℚ[X]} [Fact (Irreducible p)] {a n k : ℕ}

theorem order_sqrt_discr (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p) :
    ENNReal.ofReal (Real.sqrt |(Algebra.discr ℚ (AdjoinRoot.powerBasis hm.ne_zero).basis : ℝ)|) =
      orderIndex p * adelicSqrtDiscr (AdjoinRoot p) := by
  rw [power_discr hm hi,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,
    abs_mul,abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top (adelicSqrtDiscr_ne_top _)).mp
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),adelicSqrtDiscr,ENNReal.coe_toReal,
    Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs]

theorem orbit_cancel (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p)
    (n a : ℕ) (T : ℝ) :
    orbitCost n a p.natDegree T (Algebra.discr ℚ (AdjoinRoot.powerBasis hm.ne_zero).basis : ℝ) *
      (orderIndex p : ℝ≥0∞)^(a^2) * adelicSqrtDiscr (AdjoinRoot p)^(a^2) =
      cost n p.natDegree * ENNReal.ofReal T ^ (a^2*p.natDegree.choose 2) := by
  let d := (orderIndex p : ℝ≥0∞) * adelicSqrtDiscr (AdjoinRoot p)
  have he : d^(a^2) ≠ 0 := pow_ne_zero _ (mul_ne_zero
    (by exact_mod_cast (orderIndex_pos hm hi).ne') (adelicSqrtDiscr_ne_zero _))
  have ht : d^(a^2) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (adelicSqrtDiscr_ne_top _))
  rw [orbitCost,ENNReal.ofReal_inv_of_pos (by
    apply pow_pos
    rw [← ENNReal.ofReal_pos,order_sqrt_discr hm hi]
    exact pos_of_ne_zero (show d ≠ 0 from mul_ne_zero
      (by exact_mod_cast (orderIndex_pos hm hi).ne') (adelicSqrtDiscr_ne_zero _))),
    ENNReal.ofReal_pow (by positivity),order_sqrt_discr hm hi,
    mul_assoc _ (_ ^ _) (_ ^ _),← mul_pow,← mul_assoc,mul_assoc,
    ENNReal.inv_mul_cancel he ht,mul_one]

theorem orbital_product (hm : p.Monic) (hk : p.natDegree = k+1)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p)
    (hn : a*p.natDegree ≤ n) (T : ℝ) :
    ∃ P : PowerOrder (𝓞 (AdjoinRoot p)) k,
      algebraMap _ (AdjoinRoot p) P.θ = AdjoinRoot.root p ∧
      P.R.toAddSubgroup.index = orderIndex p ∧
      (∀ l : ℕ,l.Prime → ¬ l ∣ orderIndex p → P.padicCount a l = 1) ∧
      orbitCost n a p.natDegree T (Algebra.discr ℚ (AdjoinRoot.powerBasis hm.ne_zero).basis : ℝ) *
        (∏ l ∈ (orderIndex p).primeFactors,(P.padicCount a l : ℝ≥0∞)) *
          adelicSqrtDiscr (AdjoinRoot p)^(a^2) ≤
        cost n p.natDegree * ENNReal.ofReal T ^ (a^2*p.natDegree.choose 2) *
          ((orderIndex p).divisors.card : ℝ≥0∞)^localExponent n := by
  obtain ⟨P,hP,h,hg,hc⟩ := finite_lattice_product hm hk hi hn
  refine ⟨P,hP,h,hg,?_⟩
  have hc' : (∏ l ∈ (orderIndex p).primeFactors,(P.padicCount a l : ℝ≥0∞)) ≤
      (orderIndex p : ℝ≥0∞)^(a^2) * ((orderIndex p).divisors.card : ℝ≥0∞)^localExponent n := by
    exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' zero_le) zero_le).trans_eq ?_
  rw [← mul_assoc,mul_right_comm,orbit_cancel hm hi]
end
end Matrices.Prescribed
