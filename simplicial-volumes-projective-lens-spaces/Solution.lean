module

public import Proofs

@[expose] public section
namespace CyclicBar

variable {m : ℕ}

/-- Exact mod-two minimum detected by the carry power in positive even degree for C₂. -/
theorem even_minimum (k : ℕ) : Minimum (2*(k+1)) (evenTest (m:=2) (k+1)) (2^(k+1)) := by
  exact even_min k

/-- Exact mod-two minimum detected by the carry power followed by the parity class for C₂. -/
theorem odd_minimum (k : ℕ) : Minimum (2*k+1) (oddTest (m:=2) k) (2^k) := by
  exact odd_min k

/-- The mod-two minimum in odd degree at least three, for all positive multiples of four. -/
theorem lens_minimum [NeZero m] (hm : 4 ∣ m) (k : ℕ) :
    Minimum (2*(k+1)+1) (oddTest (m:=m) (k+1)) (3*2^k) := by
  exact lens_min hm k

/-- Integer cycles with odd evaluation after reduction, using the sum of absolute coefficients. -/
theorem integral_minimum (k : ℕ) :
    (∃ z : Formal ℤ F, Degree z (2*k+1) ∧ Closed z ∧ detected (Int.castRingHom R) k z ∧
       intMass z = 2^k) ∧
    ∀ z : Formal ℤ F, Degree z (2*k+1) → Closed z → detected (Int.castRingHom R) k z →
      2^k ≤ intMass z := by
  exact std_integral k

/-- The same minimum for cycles with 2-adic integer coefficients and the 2-adic mass. -/
theorem two_adic_minimum (k : ℕ) :
    (∃ z : Formal ℤ_[2] F, Degree z (2*k+1) ∧ Closed z ∧ detected residue4 k z ∧
       mass z = 2^k) ∧
    ∀ z : Formal ℤ_[2] F, Degree z (2*k+1) → Closed z → detected residue4 k z →
      2^k ≤ mass z := by
  exact padic_projective k

/-- A strictly larger 2-adic lower bound for all positive multiples of eight. -/
theorem two_adic_lens_bound {m : ℕ} [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Formal ℤ_[2] (ZMod m))
    (u : Degree z (2*(k+1)+1)) (h : Closed z) (v : detected residue4 (k+1) z) :
    2^(k+2) ≤ mass z := by
  exact padic_lens hm k z u h v

/-- Already at precision four the cost, counted in half-units, gives the stronger bound. -/
theorem precision_bound [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Weighted (ZMod m))
    (u : Uniform4 z (2*(k+1)+1)) (h : Cycle4 z)
    (d : eval (reduction z) (oddTest (k+1)) = 1) :
    8*2^k ≤ cost z := by
  exact cost_bound hm k z u h d

/-- Up to order, any three detected mod-two words have the half-turn pattern. -/
theorem three_word_classification [NeZero m] (hm : 8 ∣ m) (a b c u v w r s t : ZMod m)
    (hz : Cycle [[a,b,c],[u,v,w],[r,s,t]])
    (e : eval [[a,b,c],[u,v,w],[r,s,t]] (oddTest 1) = 1) :
    Matches a b c u v w r s t ∨ Matches a b c r s t u v w ∨ Matches u v w r s t a b c := by
  exact classify hm (mkValid (by omega) hz e)

end CyclicBar
