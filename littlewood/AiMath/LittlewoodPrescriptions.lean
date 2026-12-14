module

public import AiMath.LittlewoodResidueTests
public import AiMath.LittlewoodCoefficients

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- A fixed prescription modulo eight on exceptional positions; elsewhere
use the sign specified by the residue modulo four. This is defined for all
sampled lifts before asking whether an integral factorization exists. -/
noncomputable def prescribedCoeff (T : Finset ℕ) (r : ℕ → ZMod 8)
    (p : (ZMod 4)[X]) (i : ℕ) : ZMod 8 :=
  if i ∈ T then r i else (signOfFour (p.coeff i) : ZMod 8)

theorem signOfFour_int_sign (z : ℤ) (hz : z=1 ∨ z= -1) :
    signOfFour (z : ZMod 4)=z := by
  rcases hz with h | h <;> subst z <;> decide

/-- Every compatible integral coefficient is reproduced exactly modulo eight. -/
theorem prescribedCoeff_matches (T : Finset ℕ) (r : ℕ → ZMod 8)
    (p : ℤ[X]) (i : ℕ)
    (hr : i ∈ T → r i = (p.coeff i : ZMod 8))
    (hs : i ∉ T → p.coeff i=1 ∨ p.coeff i= -1) :
    prescribedCoeff T r (p.map (Int.castRingHom (ZMod 4))) i = (p.coeff i : ZMod 8) := by
  unfold prescribedCoeff
  split_ifs with h
  · exact hr h
  · rw [coeff_map]
    change (signOfFour (p.coeff i : ZMod 4) : ZMod 8) = (p.coeff i : ZMod 8)
    rw [signOfFour_int_sign _ (hs h)]

/-- A fixed prescription does not disclose fresh bits: its decoded prefix
only uses the already known prefix of the polynomial modulo four. -/
theorem prescribedCoeff_prefix (T : Finset ℕ) (r : ℕ → ZMod 8)
    (p q : (ZMod 4)[X]) (j : ℕ)
    (hp : ∀ i < j, p.coeff i=q.coeff i) :
    ∀ i < j, prescribedCoeff T r p i = prescribedCoeff T r q i := by
  intro i hi
  unfold prescribedCoeff
  rw [hp i hi]

noncomputable def prescriptionRhs (j : ℕ) (pl ph ql qh : ℕ → ZMod 8) : ZMod 8 :=
  ∑ i ∈ Finset.Ico 1 j, (ql i * qh (j-i) - pl i * ph (j-i))

theorem prescriptionRhs_prefix (j : ℕ) (pl ph ql qh pl' ph' ql' qh' : ℕ → ZMod 8)
    (hpl : ∀ i < j, pl i=pl' i) (hph : ∀ i < j, ph i=ph' i)
    (hql : ∀ i < j, ql i=ql' i) (hqh : ∀ i < j, qh i=qh' i) :
    prescriptionRhs j pl ph ql qh=prescriptionRhs j pl' ph' ql' qh' := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi0,hij⟩ := Finset.mem_Ico.mp hi
  rw [hpl i hij, hql i hij, hph (j-i) (by omega), hqh (j-i) (by omega)]

#print axioms prescribedCoeff_matches
#print axioms prescribedCoeff_prefix
#print axioms prescriptionRhs_prefix
end AiMath.Littlewood
