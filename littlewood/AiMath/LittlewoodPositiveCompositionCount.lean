module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- Positive magnitudes, with total at most M, indexed in support order. -/
abbrev PositiveMagnitudes (M s : ℕ) :=
  {a : Fin s → Fin (M+1) // (∀ i, 0<(a i).val) ∧ ∑ i,(a i).val ≤ M}

theorem positive_magnitudes_card_le (M s : ℕ) :
    Fintype.card (PositiveMagnitudes M s) ≤ M.choose s := by
  by_cases hs : s≤M
  · let target := (Finset.univ : Finset (Fin (s+1))).finsuppAntidiag (M-s)
    let f : PositiveMagnitudes M s → target := fun a =>
      ⟨Finsupp.equivFunOnFinite.symm
        (Fin.cons (M-(∑ i,(a.val i).val)) (fun i => (a.val i).val-1)), by
          rw [Finset.mem_finsuppAntidiag]
          constructor
          · change (∑ i : Fin (s+1), Fin.cons (M-(∑ j,(a.val j).val))
                (fun j => (a.val j).val-1) i)=M-s
            rw [Fin.sum_cons]
            have he : (∑ i, ((a.val i).val-1))+s=∑ i,(a.val i).val := by
              calc
                _ = ∑ i, (((a.val i).val-1)+1) := by
                  rw [Finset.sum_add_distrib]
                  simp
                _ = _ := Finset.sum_congr rfl (fun i _ => by have := a.property.1 i; omega)
            have := a.property.2
            omega
          · exact Finset.subset_univ _⟩
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      funext i
      apply Fin.ext
      have he := congrArg (fun x : target => x.val i.succ) h
      change (a.val i).val-1=(b.val i).val-1 at he
      have := a.property.1 i
      have := b.property.1 i
      omega
    have hc := Fintype.card_le_of_injective f hf
    have ht : Fintype.card target=M.choose s := by
      rw [Fintype.card_coe]
      dsimp [target]
      rw [Finset.card_finsuppAntidiag_nat_eq_choose]
      simp only [Finset.card_univ,Fintype.card_fin]
      have he : s+1+(M-s)-1=M := by omega
      rw [he,Nat.choose_symm (by omega)]
    exact hc.trans_eq ht
  · haveI : IsEmpty (PositiveMagnitudes M s) := ⟨by
      intro a
      have he : s≤∑ i,(a.val i).val := by
        calc
          _ = ∑ _ : Fin s, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i _ => a.property.1 i)
      have := a.property.2
      omega⟩
    simp

#print axioms positive_magnitudes_card_le
end AiMath.Littlewood
