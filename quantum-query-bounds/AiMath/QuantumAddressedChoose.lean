module

public import AiMath.QuantumAddressedSampling
public import AiMath.QuantumAddressedCoordinates

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

theorem addressed_card_count {k : ℕ} (y : Cube k) :
    ((cubeSubsetEquiv k y).card : ℝ) = realBitCount y := by
  change ((Finset.univ.filter (fun i : Fin k => y i=true)).card:ℝ) =
    ∑ i : Fin k, if y i then 1 else 0
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases y i <;> simp

/-- The probability budget produces precisely the bounded finite tables
used by the physical family theorem. -/
theorem addressed_choose_table {m k : ℕ} {p t ε : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hbudget : ((2:ℝ)^m)^2*(1-2*p*(1-p))^k + (2:ℝ)^m*Real.exp (-t) +
      (2:ℝ)^k*(2*Real.exp (-(2:ℝ)^m*ε^2/8)) < 1) :
    ∃ v : Cube m → Cube k, Function.Injective v ∧
      (∀ a, (cubeSubsetEquiv k (v a)).card ≤ ⌈3*(k:ℝ)*p+t⌉₊) ∧
      ∀ S : Finset (Fin k), |(∑ a, walsh S (v a))/Fintype.card (Cube m) -
        (1-2*p)^S.card| ≤ ε := by
  obtain ⟨v,hv,hs,hf⟩ := addressed_sampling_exists hp hp1 hε hbudget
  refine ⟨v,hv,?_,fun S => (hf S).le⟩
  intro a
  have hh : ((cubeSubsetEquiv k (v a)).card:ℝ) ≤ 3*(k:ℝ)*p+t := by
    rw [addressed_card_count]
    exact (hs a).le
  exact_mod_cast hh.trans (Nat.le_ceil (3*(k:ℝ)*p+t))

#print axioms addressed_choose_table
end AiMath.Quantum
