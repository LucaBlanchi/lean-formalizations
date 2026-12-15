module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace Matrices

open MulAction

/-- In a finite transitive action, if each element fixes at least one point,
the identity cannot fix more than one, by Burnside's formula. -/
theorem subsingleton_of_forall_fixed {G X : Type*} [Group G] [Finite G] [Finite X]
    [Nonempty X] [MulAction G X] [IsPretransitive G X]
    (h : ∀ g : G, ∃ x : X, g • x = x) : Subsingleton X := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite X
  have _ : Subsingleton (Quotient (orbitRel G X)) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  have hcard : Fintype.card (Quotient (orbitRel G X)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary X), fun _ => Subsingleton.elim _ _⟩
  have hsum := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [hcard, one_mul] at hsum
  constructor
  intro x y
  by_contra hne
  have hlt : (∑ _g : G, (1 : ℕ)) < ∑ g : G, Fintype.card (fixedBy X g) := by
    apply Finset.sum_lt_sum
    · intro g _
      obtain ⟨z, hz⟩ := h g
      exact Fintype.card_pos_iff.mpr ⟨⟨z, mem_fixedBy.mpr hz⟩⟩
    · refine ⟨1, Finset.mem_univ _, Fintype.one_lt_card_iff.mpr ?_⟩
      exact ⟨⟨x, mem_fixedBy.mpr (one_smul G x)⟩, ⟨y, mem_fixedBy.mpr (one_smul G y)⟩,
        fun he => hne (congrArg Subtype.val he)⟩
  rw [hsum] at hlt
  simp at hlt

/-- §3. Every conjugacy class must be tested in the full product group. -/
theorem eq_top_of_meets_conjugacy_classes {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (h : ∀ g : G, ∃ y ∈ H, IsConj g y) : H = ⊤ := by
  have hfix : ∀ g : G, ∃ x : G ⧸ H, g • x = x := by
    intro g
    obtain ⟨y, hy, hg⟩ := h g
    obtain ⟨c, rfl⟩ := isConj_iff.mp hg
    refine ⟨(↑(c⁻¹) : G ⧸ H), ?_⟩
    change (↑(g * c⁻¹) : G ⧸ H) = ↑(c⁻¹)
    apply Eq.symm
    rw [QuotientGroup.eq, inv_inv, ← mul_assoc]
    exact hy
  have _ := subsingleton_of_forall_fixed hfix
  apply top_unique
  intro g _
  have hx : (↑(1 : G) : G ⧸ H) = ↑g := Subsingleton.elim _ _
  simpa using QuotientGroup.eq.mp hx

/-- A single element of the subgroup must realize all prescribed coordinate
classes simultaneously. Coordinatewise conjugators then assemble into one. -/
theorem eq_top_of_joint_conjugacy_classes {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (H : Subgroup (∀ i, G i))
    (h : ∀ g : ∀ i, G i, ∃ y ∈ H, ∀ i, IsConj (g i) (y i)) : H = ⊤ := by
  apply eq_top_of_meets_conjugacy_classes
  intro g
  obtain ⟨y, hy, hg⟩ := h g
  let c := fun i => (isConj_iff.mp (hg i)).choose
  exact ⟨y, hy, isConj_iff.mpr ⟨c, funext fun i => (isConj_iff.mp (hg i)).choose_spec⟩⟩

end Matrices
