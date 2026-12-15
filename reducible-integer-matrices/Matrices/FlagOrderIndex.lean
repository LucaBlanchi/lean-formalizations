module

public import Matrices.FlagVariables
public import Matrices.BlockTriangular
public import Mathlib.Data.Sigma.Order
public import Mathlib.Data.Finset.Sort

@[expose] public section


namespace Matrices
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ)

def orderedBlockIndex : BlockIndex m ≃ Fin (∑ i, m i) :=
  toLex.trans (Fintype.orderIsoFinOfCardEq (Lex (BlockIndex m)) (by
    rw [← Fintype.card_congr (toLex : BlockIndex m ≃ Lex (BlockIndex m))]
    simp [BlockIndex, Fintype.card_sigma])).symm.toEquiv

theorem orderedBlockIndex_lt (x y : BlockIndex m) :
    orderedBlockIndex m x < orderedBlockIndex m y ↔
      Sigma.Lex (· < ·) (fun _ => (· < ·)) x y := by
  unfold orderedBlockIndex
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
  rfl

theorem orderedBlockIndex_within {i : Fin r} {a b : Fin (m i)} (h : a < b) :
    orderedBlockIndex m ⟨i,a⟩ < orderedBlockIndex m ⟨i,b⟩ :=
  (orderedBlockIndex_lt m _ _).mpr (.right _ _ h)

theorem orderedBlockIndex_between {i j : Fin r} (h : i < j) (a : Fin (m i)) (b : Fin (m j)) :
    orderedBlockIndex m ⟨i,a⟩ < orderedBlockIndex m ⟨j,b⟩ :=
  (orderedBlockIndex_lt m _ _).mpr (.left _ _ h)

abbrev FlagUpperIndex :=
  (Σ i, UpperPair (m i)) ⊕ (Σ p : UpperPair r, Fin (m p.val.1) × Fin (m p.val.2))

def flagUpperEntry : FlagUpperIndex m → UpperPair (∑ i, m i) :=
  Sum.elim (fun p =>
      ⟨(orderedBlockIndex m ⟨p.1,p.2.val.1⟩,orderedBlockIndex m ⟨p.1,p.2.val.2⟩),
        orderedBlockIndex_within m p.2.property⟩)
    (fun p =>
      ⟨(orderedBlockIndex m ⟨p.1.val.1,p.2.1⟩,orderedBlockIndex m ⟨p.1.val.2,p.2.2⟩),
        orderedBlockIndex_between m p.1.property _ _⟩)

theorem flagUpperEntry_surjective : Function.Surjective (flagUpperEntry m) := by
  rintro ⟨⟨a,b⟩,h⟩
  obtain ⟨x,rfl⟩ := (orderedBlockIndex m).surjective a
  obtain ⟨y,rfl⟩ := (orderedBlockIndex m).surjective b
  rcases (orderedBlockIndex_lt m x y).mp h with (⟨a,b,hab⟩|⟨a,b,hab⟩)
  · exact ⟨.inr ⟨⟨(_,_),hab⟩,(a,b)⟩,rfl⟩
  · exact ⟨.inl ⟨_,⟨(a,b),hab⟩⟩,rfl⟩

theorem flagUpperEntry_injective : Function.Injective (flagUpperEntry m) := by
  rintro (⟨i,⟨⟨a,b⟩,h⟩⟩|⟨⟨⟨i,j⟩,h⟩,a,b⟩)
    (⟨i',⟨⟨a',b'⟩,h'⟩⟩|⟨⟨⟨i',j'⟩,h'⟩,a',b'⟩) he <;>
      simp only [flagUpperEntry, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq,
        Equiv.apply_eq_iff_eq, Sigma.mk.injEq] at he
  · obtain ⟨⟨rfl,ha⟩,_,hb⟩ := he
    cases ha; cases hb; rfl
  · obtain ⟨⟨rfl,_⟩,rfl,_⟩ := he
    exact (lt_irrefl _ h').elim
  · obtain ⟨⟨rfl,_⟩,rfl,_⟩ := he
    exact (lt_irrefl _ h).elim
  · obtain ⟨⟨rfl,ha⟩,rfl,hb⟩ := he
    cases ha; cases hb; rfl

def flagUpperEquiv : FlagUpperIndex m ≃ UpperPair (∑ i, m i) :=
  Equiv.ofBijective _ ⟨flagUpperEntry_injective m, flagUpperEntry_surjective m⟩

end
end Matrices
