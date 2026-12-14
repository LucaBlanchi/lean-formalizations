module

public import AiMath.LittlewoodPrescriptions
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Four residue arrays only on the finite exceptional set. Values outside
that set do not form part of a prescription and are always extended by zero. -/
abbrev FiniteFourPrescription (T : Finset ℕ) := Fin 4 → T → ZMod 8

noncomputable def extendFinitePrescription (T : Finset ℕ) (r : T → ZMod 8) (j : ℕ) : ZMod 8 :=
  if h : j∈T then r ⟨j,h⟩ else 0

theorem extendFinitePrescription_on (T : Finset ℕ) (r : T → ZMod 8) (j : ℕ) (hj : j∈T) :
    extendFinitePrescription T r j=r ⟨j,hj⟩ := by simp [extendFinitePrescription,hj]

theorem finiteFourPrescription_card (T : Finset ℕ) :
    Fintype.card (FiniteFourPrescription T)=8^(4*T.card) := by
  simp only [FiniteFourPrescription,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card]
  rw [← pow_mul,Nat.mul_comm T.card 4]

/-- Finite prescriptions cover four actual integral polynomial windows
whenever the common exceptional set contains their non-sign positions. -/
theorem four_polynomial_prescription_coverage (N : ℕ) (T : Finset ℕ) (p : Fin 4 → ℤ[X])
    (hs : ∀ i j, j≤N → j∉T → (p i).coeff j=1 ∨ (p i).coeff j= -1) :
    ∃ r : FiniteFourPrescription T, ∀ q ρ,
      (q,ρ) ∈ [(p 0,extendFinitePrescription T (r 0)),(p 1,extendFinitePrescription T (r 1)),
        (p 2,extendFinitePrescription T (r 2)),(p 3,extendFinitePrescription T (r 3))] →
      (∀ j≤N, j∈T → ρ j=(q.coeff j:ZMod 8)) ∧
      (∀ j≤N, j∉T → q.coeff j=1 ∨ q.coeff j= -1) := by
  let r : FiniteFourPrescription T := fun i j => ((p i).coeff j.val:ZMod 8)
  have he (i : Fin 4) :
      (∀ j≤N, j∈T → extendFinitePrescription T (r i) j=((p i).coeff j:ZMod 8)) ∧
      (∀ j≤N, j∉T → (p i).coeff j=1 ∨ (p i).coeff j= -1) := by
    constructor
    · intro j _hj hjT
      rw [extendFinitePrescription_on T (r i) j hjT]
    · exact hs i
  refine ⟨r,?_⟩
  intro q ρ hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with hm | hm | hm | hm
  · cases hm; exact he 0
  · cases hm; exact he 1
  · cases hm; exact he 2
  · cases hm; exact he 3

#print axioms four_polynomial_prescription_coverage
end AiMath.Littlewood
