module
public import Proofs

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Monoid Function
universe u

section
variable {G H B : Type u} [Group G] [Group H] [Group B]
/-- Glue two homogeneous quasimorphisms using the dual adjustment inequality. -/
theorem glue {l : B →* G} {r : B →* H}
    (h : CH l r) : Gluing l r (first l r) (second l r) := by
  exact gluing_of_adjustment h

/-- Extension without increasing defect preserves every dual bound. -/
theorem cost_preserved {i : G →* H} (hi : Preserves i)
    {d : ℝ} (hd : 0 ≤ d) (x : Chain G) (b : ℝ) :
    Cost d (push i x) b ↔ Cost d x b := by
  exact hi.bound hd x b

end
section
variable {L D E J : Type u} [Group L] [Group D] [Group E] [Group J]
variable (i : E →* D) (j : DoubleFree D →* J) (C : Central L (DoubleFree D))

/-- Diagonal embedding into the pushout along a central quotient. -/
theorem diagonal (hi : Injective i) (hi' : Preserves i)
    (hj : Injective j) (lift : Lifts E)
    (free : CH (unitMap (D := D)) (unitMap (D := D)))
    (adj : CH j C.edge) :
    ∃ k : E →* Amalgam j C.edge, Injective k ∧ Preserves k := by
  exact diagonal_extension i j C hi hi' hj lift free adj

end
section
variable {E D J : Type u} [Group E] [Group D] [Group J]
/-- Pass from finite normal generation to finite generation. -/
theorem first_stage (i : E →* D) (j : DoubleFree D →* J)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E)
    (normal : (⊤ : Subgroup D).IsFinitelyNormallyGenerated) [Group.FG J]
    (free : CH (unitMap (D := D)) (unitMap (D := D)))
    (adj : CH j (cover (MonoidHom.id (DoubleFree D)) surjective_id).edge) :
    ∃ (K : Type u) (_ : Group K), Group.FG K ∧ ∃ k : E →* K, Injective k ∧ Preserves k := by
  exact stage_one i j hi hi' hj lift normal free adj

/-- Finite presentation and simultaneous preservation at the second stage. -/
theorem second_stage {F : Type u} [Group F] [Group.IsFinitelyPresented F]
    [Group.IsFinitelyPresented J] {S : Set F} (gen : Subgroup.closure S = ⊤) (hs : S.Finite)
    (i : E →* D) (j : DoubleFree D →* J) (p : F →* DoubleFree D) (hp : Surjective p)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E)
    (free : CH (unitMap (D := D)) (unitMap (D := D)))
    (adj : CH j (cover p hp).edge) :
    Group.IsFinitelyPresented (Presented p hp j) ∧
      ∃ k : E →* Presented p hp j, Injective k ∧ Preserves k := by
  exact stage_two gen hs i j p hp hi hi' hj lift free adj

end
namespace Lattice
open Set Filter Topology
/-- Finite strips and monotone interpolation for any dense lattice projection. -/
theorem any_dense (a : V) (dense : DenseRange (fun z => proj a (point z)))
    (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ (T : Table) (N : (ℕ → ℝ) → Seminorm ℝ W), T.Realizes a R N := by
  exact prescribed a dense R hR

/-- Existence with one-dimensional kernel. No effectivity assertion. -/
theorem prescribed_values :
    ∃ a : V, ∀ R : ℕ → ℝ, (∀ e, 0 < R e) →
      ∃ (T : Table) (N : (ℕ → ℝ) → Seminorm ℝ W), T.Realizes a R N := by
  exact rank_five

end Lattice

namespace Two
open Function
/-- Every countable perfect group embeds in a two-generator group preserving all homogeneous quasimorphisms without defect increase. -/
theorem two_generators (G : Type) [Group G] [Countable G] [Group.IsPerfect G] :
    ∃ (H : Type) (_ : Group H), Binary H ∧
      ∃ ι : G →* H, Injective ι ∧ Preserves ι := by
  exact binary_embedding G

end Two

namespace Rot
open Two
open scoped commutatorElement

/-- Every countable family of uniformly displacement-bounded tuples of circle lifts lies in a finitely generated subgroup of the product. -/
theorem finite_encoding (X : Type) (S : Set (X → U)) (hc : S.Countable)
    (h : ∀ f ∈ S, Limited f) :
    ∃ H : Subgroup (X → U), H.FG ∧ S ⊆ H := by
  exact bounded_subgroup X S hc h

/-- The stable commutator length of a translation in the full group of lifts. -/
theorem translation_scl (t : ℝ) : scl (tr t) = |t|/2 := by
  exact sharp_rotations t

/-- Simultaneously prescribe any countable family of seminorms on free abelian blocks in one two-generator group. No effectiveness or finite presentation requirement. -/
theorem prescribe (I J : Type) [Nonempty I] [Countable I] [Countable J]
    (N : I → Seminorm ℝ (J →₀ ℝ)) :
    ∃ (G : Type) (_ : Group G), Binary G ∧ ∃ ι : Grid I J →* G, Injective ι ∧
      (∀ i v, scl (ι (Multiplicative.ofAdd (Finsupp.single i v))) = N i (scalar v)) ∧
      ∀ e : Grid I J, IsGreatest (Set.range fun i => N i (scalar (e.toAdd i))) (scl (ι e)) := by
  exact binary_scl I J N

end Rot
end DiagonalAmalgam
