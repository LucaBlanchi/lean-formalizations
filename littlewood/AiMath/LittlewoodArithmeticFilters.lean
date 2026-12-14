module

public import AiMath.LittlewoodCorollary12Targets
public import Mathlib.Data.Nat.Prime.Pow
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace AiMath.Littlewood
open Filter
open scoped Classical

def leastPrimeFilter (ell : ℕ) : Filter ℕ :=
  atTop ⊓ Filter.principal {n : ℕ | Odd (n+1) ∧ (n+1).minFac=ell}

theorem leastPrimeFilter_le_atTop (ell : ℕ) : leastPrimeFilter ell≤atTop := inf_le_left

theorem eventually_leastPrimeFilter (ell : ℕ) :
    ∀ᶠ n : ℕ in leastPrimeFilter ell,Odd (n+1) ∧ (n+1).minFac=ell := by
  rw [leastPrimeFilter,eventually_inf_principal]
  exact Filter.Eventually.of_forall (fun n hn => hn)

/-- The arithmetic subsequence is genuinely unbounded: coefficient counts
ell^(a+1) give explicit witnesses beyond every degree threshold. -/
theorem leastPrimeFilter_neBot {ell : ℕ} (hp : ell.Prime) (hell : Odd ell) : NeBot (leastPrimeFilter ell) := by
  have hpow : ∀ a : ℕ,a+2≤ell^(a+1) := by
    intro a
    induction a with
    | zero => simpa using hp.two_le
    | succ a ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul ih hp.two_le
      omega
  apply frequently_iff_neBot.mp
  rw [frequently_atTop]
  intro a
  let n := ell^(a+1)-1
  have he : n+1=ell^(a+1) := Nat.sub_add_cancel (by have := hpow a; omega)
  refine ⟨n,by have := hpow a; dsimp [n]; omega,?_⟩
  rw [he]
  exact ⟨hell.pow,hp.pow_minFac (by omega)⟩

theorem oddCoefficientFilter_neBot : NeBot
    ((atTop : Filter ℕ) ⊓ Filter.principal {n : ℕ | Odd (n+1)}) := by
  apply frequently_iff_neBot.mp
  rw [frequently_atTop]
  intro a
  exact ⟨2*a,by omega,⟨a,rfl⟩⟩

#print axioms leastPrimeFilter_neBot
end AiMath.Littlewood
