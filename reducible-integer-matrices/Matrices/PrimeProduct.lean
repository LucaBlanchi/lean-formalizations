module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section


namespace Matrices
open Finset

/-- Distinct primes above a threshold, with a quadratic logarithmic cost for their product. -/
theorem exists_prime_product (P s : ℕ) (hP : 0 < P) :
    ∃ S : Finset ℕ, S.card = s ∧
      (∀ p ∈ S, Nat.Prime p ∧ P < p) ∧ ∏ p ∈ S,p ≤ (2^s*P)^s := by
  classical
  have hex (i : Fin s) : ∃ p, Nat.Prime p ∧ 2^i.val*P < p ∧ p ≤ 2*(2^i.val*P) :=
    Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose p hp hlo hhi using hex
  have hmono : StrictMono p := by
    intro i j hij
    have he : 2*(2^i.val*P) ≤ 2^j.val*P := by
      rw [← mul_assoc,← pow_succ']
      gcongr
      exact Nat.succ_le_of_lt hij
    exact (hhi i).trans_lt (he.trans_lt (hlo j))
  refine ⟨univ.image p,?_,?_,?_⟩
  · rw [card_image_of_injective _ hmono.injective,card_univ,Fintype.card_fin]
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    refine ⟨hp i,lt_of_le_of_lt ?_ (hlo i)⟩
    exact le_mul_of_one_le_left hP.le (Nat.one_le_pow _ _ (by decide))
  · rw [prod_image hmono.injective.injOn]
    calc
      _ ≤ ∏ _i : Fin s, (2^s*P) := by
        apply prod_le_prod
        intro i _
        refine (hhi i).trans ?_
        rw [← mul_assoc,← pow_succ']
        gcongr
        exact i.isLt
      _ = _ := by simp

end Matrices
