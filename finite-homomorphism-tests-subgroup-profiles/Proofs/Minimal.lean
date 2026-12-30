module

public import Proofs.Six

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

namespace Cut
variable {X Y T : Type} [Group X] [Group Y] [Group T]
  [Finite X] [Finite Y] [Finite T]

def Minimum (h : (X T : Type) → [Group X] → [Group T] → ℕ)
    (X Y : Type) [Group X] [Group Y] (m : ℕ) :=
  (∀ (T : Type) [Group T] [Finite T], Nat.card T < m → h X T = h Y T) ∧
  ∃ (T : Type) (_ : Group T) (_ : Finite T), Nat.card T = m ∧ h X T ≠ h Y T

omit [Finite X] [Finite Y] in
lemma min_of_le {c : (X T : Type) → [Group X] → [Group T] → ℕ} (m : ℕ)
    (small : ∀ (T : Type) [Group T] [Finite T], Nat.card T < m → c X T = c Y T)
    (sharp : (∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ m → c X T = c Y T) → False) :
    Minimum c X Y m := by
  refine ⟨small,?_⟩
  by_contra! h
  exact sharp fun T _ _ ht => ht.eq_or_lt.elim (h T inferInstance inferInstance) (small T)

lemma left_min (small : ∀ (U : Type) [Group U] [Finite U],
    Nat.card U < Nat.card T → hL X U = hL Y U)
    (j : T →* X) (hi : Function.Injective j) (hn : ∀ f : T →* Y, ¬Function.Injective f) :
    Minimum hL X Y (Nat.card T) := by
  apply min_of_le _ small
  intro h
  let I := OrderDual {N : Subgroup T // N.Normal}
  let _ := Fintype.ofFinite I
  let z : I := kerIx X j
  have e := exact_counts (kerIx X (T := T)) (kerIx Y) (fun N => by
    let _ := N.ofDual.property
    have le := Nat.card_le_card_of_surjective (QuotientGroup.mk' N.ofDual.val)
      QuotientGroup.mk_surjective
    exact (left_sub X N.ofDual.val).trans ((h _ le).trans (left_sub Y N.ofDual.val).symm)) z
  have p : 0 < Nat.card {x : T →* X // kerIx X x = z} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨j,rfl⟩⟩,inferInstance⟩
  rw [e] at p
  obtain ⟨f,hf⟩ := (Nat.card_pos_iff.mp p).1
  exact hn f ((MonoidHom.ker_eq_bot_iff f).mp
    ((congrArg (fun N : I => N.ofDual.val) hf).trans (j.ker_eq_bot hi)))

lemma right_min (small : ∀ (U : Type) [Group U] [Finite U],
    Nat.card U < Nat.card X → hR X U = hR Y U)
    (hxy : Nat.card X = Nat.card Y) (hn : IsEmpty (X ≃* Y)) :
    Minimum hR X Y (Nat.card X) := by
  apply min_of_le _ small
  intro h
  let _ := Fintype.ofFinite (Subgroup X)
  have e := exact_counts (fun f : X →* X => f.range) (fun f : Y →* X => f.range)
    (fun B => (right_sub X B).trans ((h _ B.card_le_card_group).trans
      (right_sub Y B).symm)) ⊤
  have p : 0 < Nat.card {f : X →* X // f.range = ⊤} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id X,MonoidHom.range_eq_top.mpr Function.surjective_id⟩⟩,
      inferInstance⟩
  rw [e] at p
  obtain ⟨f,hf⟩ := (Nat.card_pos_iff.mp p).1
  exact hn.false (MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨MonoidHom.range_eq_top.mp hf,hxy.symm⟩)).symm

end Cut
end TwoProfiles.Planes
