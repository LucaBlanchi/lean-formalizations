module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace Matrices
open MulAction Finset

/-- A finite transitive action in which every element fixes a point has only one point. -/
theorem subsingleton_of_all_fixed {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [MulAction G X] [IsPretransitive G X]
    (h : ∀ g : G, ∃ x : X, g • x = x) : Subsingleton X := by
  classical
  have : Nonempty X := (h 1).nonempty
  have : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  let : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  let (g : G) : Fintype (fixedBy X g) := Fintype.ofFinite _
  have : Nonempty (orbitRel.Quotient G X) :=
    ⟨Quotient.mk _ (Classical.arbitrary X)⟩
  let : Unique (orbitRel.Quotient G X) :=
    { default := Classical.arbitrary _
      uniq := fun _ => Subsingleton.elim _ _ }
  have hs := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [Fintype.card_unique,one_mul] at hs
  have hp (g : G) : 1 ≤ Fintype.card (fixedBy X g) := by
    obtain ⟨x,hx⟩ := h g
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  suffices hc : Fintype.card X ≤ 1 from ⟨Fintype.card_le_one_iff.mp hc⟩
  by_contra hn
  have hi : 1 < Fintype.card (fixedBy X (1 : G)) := by
    let e : fixedBy X (1 : G) ≃ X :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x,one_smul G x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact Nat.lt_of_not_ge hn
  have he := Finset.sum_lt_sum (s := univ) (fun g _ => hp g) ⟨1,mem_univ _,hi⟩
  simp [hs] at he

/-- A subgroup meeting every conjugacy class of a finite group is the whole group. -/
theorem subgroup_eq_top_of_conjugates {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (h : ∀ g : G, ∃ a : G, a⁻¹*g*a ∈ H) : H = ⊤ := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hf : ∀ g : G, ∃ x : G ⧸ H, g • x = x := by
    intro g
    obtain ⟨a,ha⟩ := h g
    refine ⟨QuotientGroup.mk a, QuotientGroup.eq.mpr ?_⟩
    simpa [mul_assoc] using H.inv_mem ha
  let : Subsingleton (G ⧸ H) := subsingleton_of_all_fixed hf
  apply top_unique
  intro g _
  have he : (QuotientGroup.mk (1:G) : G ⧸ H) = QuotientGroup.mk g := Subsingleton.elim _ _
  simpa using QuotientGroup.eq.mp he

end Matrices
