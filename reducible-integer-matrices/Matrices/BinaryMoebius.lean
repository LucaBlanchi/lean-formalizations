module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

theorem divisor_mobius_real (k : ℕ) :
    (∑ p ∈ k.divisorsAntidiagonal, (μ p.1 : ℝ)) = if k = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.one_apply,← ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  have hn := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).ne'
  simp [ArithmeticFunction.zeta_apply_ne hn]

theorem mobius_sum_product (N : ℕ) (f : ℕ → ℝ) (hz : ∀ k, N < k → f k = 0) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (μ a : ℝ) * f (a*b)) = f 1 := by
  by_cases hn : N = 0
  · rw [hz 1 (by omega),hn]
    simp
  let s := Icc 1 N ×ˢ Icc 1 N
  let g : ℕ × ℕ → ℕ := fun p => p.1*p.2
  have hm : ∀ p ∈ s, g p ∈ Icc 1 (N*N) := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1,
      Nat.mul_le_mul (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2⟩
  let w := fun p : ℕ × ℕ => (μ p.1 : ℝ) * f (g p)
  change (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w (a,b)) = _
  rw [← Finset.sum_product,← Finset.sum_fiberwise_of_maps_to hm w]
  have he (k) (hk : k ∈ Icc 1 (N*N)) :
      (∑ p ∈ s.filter (fun p => g p = k), w p) = if k = 1 then f 1 else 0 := by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hh : (∑ p ∈ s.filter (fun p => g p = k), w p) =
        (∑ p ∈ s.filter (fun p => g p = k), (μ p.1 : ℝ))*f k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p hp => by unfold w; rw [(Finset.mem_filter.mp hp).2]
    rw [hh]
    rcases le_or_gt k N with h|h
    · have hset : s.filter (fun p => g p = k) = k.divisorsAntidiagonal := by
        ext p
        rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
        constructor
        · exact fun hp => ⟨hp.2,hk0.ne'⟩
        · intro hp
          have hd := Nat.mem_divisorsAntidiagonal.mpr hp
          have h₁ := Nat.fst_mem_divisors_of_mem_antidiagonal hd
          have h₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hd
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₁,
            (Nat.le_of_dvd hk0 (Nat.dvd_of_mem_divisors h₁)).trans h⟩,
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₂,
            (Nat.le_of_dvd hk0 (Nat.dvd_of_mem_divisors h₂)).trans h⟩⟩,hp.1⟩
      rw [hset,divisor_mobius_real]
      split
      · subst k; rw [one_mul]
      · rw [zero_mul]
    · rw [hz k h,mul_zero,ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq']
  simp [show 1 ≤ N*N from Nat.mul_pos (by omega) (by omega)]

end
end Matrices
