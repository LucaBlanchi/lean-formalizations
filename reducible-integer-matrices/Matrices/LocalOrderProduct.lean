module

public import Matrices.LocalOrderBound
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

namespace Matrices.LocalOrder.PowerOrder
noncomputable section
open Finset

variable {a k n p : ℕ} {O : Type} [CommRing O] (P : PowerOrder O k)

theorem localCount_good (a : ℕ) (hp : p.Prime) (hg : ¬ p ∣ P.R.toAddSubgroup.index) :
    P.localCount a p = 1 := by
  apply Set.ncard_eq_one.mpr
  use ⊤
  ext H
  constructor
  · intro h
    exact P.local_eq_top hp h (Nat.factorization_eq_zero_of_not_dvd hg)
  · rintro (rfl : H = ⊤)
    exact ⟨⟨0,by simp⟩,fun _ _ => Submodule.mem_top,by simp⟩

theorem product_bound [IsAddTorsionFree O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (hn : a*(k+1) ≤ n) :
    let m := P.R.toAddSubgroup.index
    (∏ p ∈ m.primeFactors,P.localCount a p) ≤ m^(a^2) * m.divisors.card^localExponent n := by
  intro m
  have he (p : ℕ) (h : p ∈ m.primeFactors) :
      P.localCount a p ≤ (p^(m.factorization p))^(a^2) *
        (m.factorization p + 1)^localExponent n := by
    rw [← pow_mul,mul_comm (m.factorization p),add_comm]
    exact (P.local_bound hn (Nat.prime_of_mem_primeFactors h)).2
  refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) he).trans_eq ?_
  rw [prod_mul_distrib,prod_pow,prod_pow,← Nat.prod_primeFactors_pow_factorization P.full,
    ← Nat.card_divisors P.full]

end
end Matrices.LocalOrder.PowerOrder
