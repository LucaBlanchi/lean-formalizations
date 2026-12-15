module

public import Matrices.ExceptionalTrace
public import Matrices.ExceptionalSmithBound
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

namespace Matrices

open NumberField Module Algebra Matrix

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] {p : ℕ}

theorem exceptional_trace_matrix (b : Basis ι ℤ (𝓞 K)) (hp : p.Prime) :
    ExceptionalSmithCondition (traceMatrix ℤ b) p (finrank ℚ K).factorial := by
  intro v hv i
  let x := b.equivFun.symm v
  have he : b.equivFun x = v := b.equivFun.apply_symm_apply _
  have hx : ((p:ℤ):𝓞 K) ∣ x := by
    refine exceptional_trace_divisible x (Int.natCast_ne_zero.mpr hp.ne_zero) ?_
    intro y
    rw [← b.sum_repr y, Finset.mul_sum, map_sum]
    refine Finset.dvd_sum fun j _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    apply dvd_mul_of_dvd_right
    have hh := hv j
    rw [← he, traceMatrix_of_basis_mulVec] at hh
    exact hh
  obtain ⟨z,hz⟩ := hx
  rw [← he, hz, ← zsmul_eq_mul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

variable (K)

/-- A bound for the wild contribution depending only on the degree. -/
theorem exceptional_discr_wild (hp : p.Prime) :
    (discr K).natAbs.factorization p ≤
      finrank ℚ K * (1+(finrank ℚ K).factorial.factorization p) := by
  have h := exceptional_det_bound hp (Nat.factorial_ne_zero _)
    (discr_ne_zero K) (exceptional_trace_matrix (RingOfIntegers.basis K) hp)
  rw [← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank] at h
  exact h

variable {K}

/-- Tame-prime discriminant exponent as corank of the reduced trace form. -/
theorem exceptional_discr_rank (b : Basis ι ℤ (𝓞 K)) [DecidableEq ι]
    (hp : p.Prime) (hlarge : finrank ℚ K < p)
    (F : Type*) [Field F] [CharP F p] :
    (discr K).natAbs.factorization p +
      ((traceMatrix ℤ b).map (Int.castRingHom F)).rank = finrank ℚ K := by
  have hn : (traceMatrix ℤ b).det ≠ 0 := by
    rw [← Algebra.discr_def, NumberField.discr_eq_discr K b]
    exact discr_ne_zero K
  have ha : ¬p ∣ (finrank ℚ K).factorial := by
    rw [hp.dvd_factorial]
    exact not_le.mpr hlarge
  have hh := exceptional_det_rank hp ha hn (exceptional_trace_matrix b hp) F
  rw [← Algebra.discr_def, NumberField.discr_eq_discr K b, ← finrank_eq_card_basis b,
    RingOfIntegers.rank] at hh
  exact hh

end Matrices
