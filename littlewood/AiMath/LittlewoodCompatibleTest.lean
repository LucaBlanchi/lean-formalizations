module

public import AiMath.LittlewoodPrescriptions
public import AiMath.LittlewoodLocalTest

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

/-- A compatible integral product identity passes the decoded modulo-eight
coefficient equation. Exceptional coefficients are prescribed independently
of the fresh lift bits. -/
theorem compatible_prescription_equation
    (pl ph ql qh : ℤ[X])
    (hpl : pl.coeff 0=1) (hph : ph.coeff 0=1)
    (hql : ql.coeff 0=1) (hqh : qh.coeff 0=1)
    (heq : pl*ph=ql*qh)
    (N : ℕ) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (hp : ∀ p r, (p,r) ∈ [(pl,rpl),(ph,rph),(ql,rql),(qh,rqh)] →
      (∀ i ≤ N, i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
      (∀ i ≤ N, i ∉ T → p.coeff i=1 ∨ p.coeff i= -1))
    (j : ℕ) (hj : 0<j) (hjN : j ≤ N) :
    let decode := fun p r => prescribedCoeff T r (p.map (Int.castRingHom (ZMod 4)))
    decode pl rpl j + decode ph rph j - decode ql rql j - decode qh rqh j =
      prescriptionRhs j (decode pl rpl) (decode ph rph) (decode ql rql) (decode qh rqh) := by
  have hm (p : ℤ[X]) (r : ℕ → ZMod 8)
      (h : (p,r) ∈ [(pl,rpl),(ph,rph),(ql,rql),(qh,rqh)]) (i : ℕ) (hi : i ≤ N) :
      prescribedCoeff T r (p.map (Int.castRingHom (ZMod 4))) i = (p.coeff i : ZMod 8) :=
    prescribedCoeff_matches T r p i ((hp p r h).1 i hi) ((hp p r h).2 i hi)
  dsimp only
  rw [hm pl rpl (by simp) j hjN, hm ph rph (by simp) j hjN,
    hm ql rql (by simp) j hjN, hm qh rqh (by simp) j hjN]
  have h := congrArg (fun z : ℤ => (z : ZMod 8))
    (current_equation pl ph ql qh hpl hph hql hqh heq hj)
  push_cast at h
  rw [h]
  unfold prescriptionRhs
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi0,hij⟩ := Finset.mem_Ico.mp hi
  rw [hm ql rql (by simp) i (by omega), hm qh rqh (by simp) (j-i) (by omega),
    hm pl rpl (by simp) i (by omega), hm ph rph (by simp) (j-i) (by omega)]

#print axioms compatible_prescription_equation
end AiMath.Littlewood
