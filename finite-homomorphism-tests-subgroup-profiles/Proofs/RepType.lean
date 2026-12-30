module

public import Proofs.GroupRing
public import Proofs.Tables

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open RingAction Finset

structure ModuleRep (Q : Type) [Group Q] (m b : ℕ) where
  M : Type
  [add : AddCommGroup M]
  [mod : Module (R Q m) M]
  [fin : Finite M]
  ind : Indecomposable (R Q m) M
  size : Nat.card M ≤ b
attribute [instance] ModuleRep.add ModuleRep.mod ModuleRep.fin

variable {Q : Type} [Group Q] {m b : ℕ}

def ModuleRep.table (x : ModuleRep Q m b) : Tables Q b :=
  (action Q m x.M).code x.size (fun _ _ => 1)

lemma ModuleRep.eq_table {x y : ModuleRep Q m b} (e : x.table = y.table) :
    Nonempty (x.M ≃ₗ[R Q m] y.M) := by
  obtain ⟨_,h,_⟩ := Act.code_eq e
  exact ⟨equiv h⟩

theorem finite_type_iff [Finite Q] : FiniteRepType (MonoidAlgebra (ZMod m) Q) ↔
    Act.Bounded Q m := by
  classical
  constructor
  · rintro ⟨I,_,M,_,_,_,_,h⟩
    refine ⟨univ.sup (fun i => Nat.card (M i)),fun A hk hi => ?_⟩
    let _ := ringModule A hk
    obtain ⟨i,⟨e⟩⟩ := h (Additive A) (ring_indec A hk hi)
    exact (Nat.card_congr e.toEquiv).le.trans
      (le_sup (f := fun i => Nat.card (M i)) (mem_univ i))
  · rintro ⟨b,hb⟩
    let _ := Fintype.ofFinite Q
    let I := Set.range (ModuleRep.table (Q := Q) (m := m) (b := b))
    let rep (i : I) := i.property.choose
    refine ⟨I,Fintype.ofFinite I,fun i => (rep i).M,fun _ => inferInstance,
      fun _ => inferInstance,fun _ => inferInstance,fun i => (rep i).ind,?_⟩
    intro N _ _ _ hn
    let x : ModuleRep Q m b :=
      ⟨N,hn,hb (action Q m N) (killed Q m N) (indec hn)⟩
    let i : I := ⟨x.table,x,rfl⟩
    have e : x.table = (rep i).table := i.property.choose_spec.symm
    exact ⟨i,ModuleRep.eq_table e⟩

end TwoProfiles.Tests
