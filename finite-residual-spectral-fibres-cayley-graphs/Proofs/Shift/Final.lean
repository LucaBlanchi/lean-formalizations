module
public import Proofs.Shift.Continuous

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

lemma related_iso {G H : Type} [Group G] [Group H] (e : G ≃* H) : Related G H :=
  ⟨⊤,⊤,inferInstance,inferInstance,⟨Subgroup.topEquiv.trans (e.trans Subgroup.topEquiv.symm)⟩⟩

lemma related_units {G H : Type} [Group G] [Group H] (h : Related G H) :
    Related (G × Unit) (H × Unit) := by
  obtain ⟨A,B,hA,hB,⟨e⟩⟩ := h
  let a : G ≃* G × Unit := MulEquiv.prodUnique.symm
  let b : H ≃* H × Unit := MulEquiv.prodUnique.symm
  exact ⟨A.map (a : G →* G × Unit),B.map (b : H →* H × Unit),
    ⟨by rw [A.index_map_equiv a];exact hA.index_ne_zero⟩,
    ⟨by rw [B.index_map_equiv b];exact hB.index_ne_zero⟩,
    ⟨(A.equivMapOfInjective a.toMonoidHom a.injective).symm.trans
      (e.trans (B.equivMapOfInjective b.toMonoidHom b.injective))⟩⟩

lemma both (u : Bits) (hu : Rich u) {n : ℕ} (hn : 2 ∣ n) (r s : P → Bool) :
    (Nonempty (J (paint u r) n ≃* J (paint u s) n) ↔ ∃ x, Move r s x) ∧
    (Related (J (paint u r) n) (J (paint u s) n) ↔ ∃ x, Move r s x) := by
  have p := fun (h : Related (J (paint u r) n) (J (paint u s) n)) =>
    converse u hn hu (related_units h)
  have q : (∃ x, Move r s x) → Nonempty (J (paint u r) n ≃* J (paint u s) n) :=
    fun ⟨_,h⟩ => forward u n h
  exact ⟨⟨fun ⟨e⟩ => p (related_iso e),q⟩,⟨p,fun h => (q h).elim related_iso⟩⟩

end FiniteResidual.Shift
