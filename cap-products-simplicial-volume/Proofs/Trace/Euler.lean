module

public import Proofs.Trace.Model

/-! The Euler bound for a finite free cochain model. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


variable {c : ℕ → ℕ} (a : Diff (Alg A) c)
  {L : Dimension (Alg B)} {f : Alg A →⋆ₐ[ℂ] Alg B}

theorem difference (ha : ComplexUpTo a m) (hn : Normalized L η)
    (h : Preserves f ξ η) :
    euler c m = (parity a ξ m 0).toReal - (parity a ξ m 1).toReal := by
  have he (ε : ℕ) (d : ℕ) (hd : d ∈ degrees m ε) : l2 a ξ d ≠ ⊤ :=
    finite_l2 a ha hn h d (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1))
  rw [characteristic a ha hn h,parity,parity,ENNReal.toReal_sum (he 0),
    ENNReal.toReal_sum (he 1), degrees,degrees,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rcases Nat.mod_two_eq_zero_or_one d with hd|hd
  · simp [hd,(Nat.even_iff.mpr hd).neg_one_pow]
  · simp [hd,(Nat.odd_iff.mpr hd).neg_one_pow]

theorem euler_bound (ha : ComplexUpTo a m) (hn : Normalized L η)
    (h : Preserves f ξ η) :
    ENNReal.ofReal |euler c m| ≤ max (parity a ξ m 0) (parity a ξ m 1) := by
  rw [difference a ha hn h]
  rcases le_total (parity a ξ m 0).toReal (parity a ξ m 1).toReal with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      (ENNReal.ofReal_toReal_le.trans (le_max_right _ _))
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      (ENNReal.ofReal_toReal_le.trans (le_max_left _ _))

end CapVolume.Trace
