module

public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
/-- The unique sign representing an odd integer modulo four. -/
def residueSign (z : ℤ) : ℤ := if z % 4 = 1 then 1 else -1

theorem residueSign_mod (z : ℤ) (hz : z % 2 = 1) :
    residueSign z % 4 = z % 4 := by
  unfold residueSign
  split_ifs <;> omega

theorem residueSign_add_two (z : ℤ) (hz : z % 2 = 1) :
    residueSign (z+2) = -residueSign z := by
  unfold residueSign
  split_ifs <;> omega

theorem residueSign_of_sign (z : ℤ) (hz : z=1 ∨ z= -1) :
    residueSign z = z := by
  rcases hz with h | h <;> subst z <;> decide

/-- The normalizing constant of an integral factor is fixed by its residue
modulo four when it is a sign. -/
theorem sign_determined_mod_four (s t : ℤ)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : s % 4 = t % 4) : s=t := by
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> omega

#print axioms residueSign_mod
#print axioms residueSign_add_two
#print axioms sign_determined_mod_four
end AiMath.Littlewood
