module

public import Matrices.LocalOrderCyclic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.IndexNSmul

@[expose] public section

namespace Matrices.LocalOrder

open Module
noncomputable section

/-- At most (j+1)^d choices of additive type. Zero exponents represent trivial summands. -/
abbrev QuotientType (d j : ℕ) := Fin d → Fin (j+1)

abbrev GroupOfType {d j : ℕ} (p : ℕ) (e : QuotientType d j) := ∀ i,ZMod (p^(e i).val)

theorem quotient_type {p d j : ℕ} (hp : p.Prime) {S : Type} [AddCommGroup S]
    (b : Basis (Fin d) ℤ S) (H : AddSubgroup S) (hi : H.index = p^j) :
    ∃ e : QuotientType d j, Nonempty ((S ⧸ H) ≃+ GroupOfType p e) := by
  let : Module.Free ℤ S := Module.Free.of_basis b
  let : Module.Finite ℤ S := Module.Finite.of_basis b
  let : H.FiniteIndex := ⟨hi.symm ▸ pow_ne_zero j hp.ne_zero⟩
  have hh : finrank ℤ H.toIntSubmodule = finrank ℤ S := H.finrank_eq_of_finiteIndex
  let a := fun i => (Submodule.smithNormalFormCoeffs b hh i).natAbs
  let z : (S ⧸ H) ≃+ ∀ i,ZMod (a i) := H.toIntSubmodule.quotientEquivPiZMod b hh
  have h : ∏ i,a i = p^j := by
    change Nat.card (S ⧸ H) = _ at hi
    simpa only [Nat.card_congr z.toEquiv,Nat.card_pi,Nat.card_zmod] using hi
  have hd (i : Fin d) : ∃ k ≤ j,a i = p^k :=
    (Nat.dvd_prime_pow hp).mp (h ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i))
  choose k hk he using hd
  refine ⟨fun i => ⟨k i,Nat.lt_succ_iff.mpr (hk i)⟩,?_⟩
  have ha : a = fun i => p^(k i) := funext he
  rw [ha] at z
  exact ⟨z⟩

end
end Matrices.LocalOrder
