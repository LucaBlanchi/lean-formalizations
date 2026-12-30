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

/-- Exact defect bound for arbitrary injective edge maps. -/
theorem glue_injective {l : B →* G} {r : B →* H}
    (hl : Injective l) (hr : Injective r) : Gluing l r (first l r) (second l r) := by
  exact Bands.exact_gluing hl hr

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
    (hj : Injective j) (lift : Lifts E) :
    ∃ k : E →* Amalgam j C.edge, Injective k ∧ Preserves k := by
  exact diagonal_extension i j C hi hi' hj lift

end
section
variable {E D J : Type u} [Group E] [Group D] [Group J]
/-- Pass from finite normal generation to finite generation. -/
theorem first_stage (i : E →* D) (j : DoubleFree D →* J)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E)
    (normal : (⊤ : Subgroup D).IsFinitelyNormallyGenerated) [Group.FG J] :
    ∃ (K : Type u) (_ : Group K), Group.FG K ∧ ∃ k : E →* K, Injective k ∧ Preserves k := by
  exact stage_one i j hi hi' hj lift normal

/-- Finite presentation and simultaneous preservation at the second stage. -/
theorem second_stage {F : Type u} [Group F] [Group.IsFinitelyPresented F]
    [Group.IsFinitelyPresented J] {S : Set F} (gen : Subgroup.closure S = ⊤) (hs : S.Finite)
    (i : E →* D) (j : DoubleFree D →* J) (p : F →* DoubleFree D) (hp : Surjective p)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E) :
    Group.IsFinitelyPresented (Presented p hp j) ∧
      ∃ k : E →* Presented p hp j, Injective k ∧ Preserves k := by
  exact stage_two gen hs i j p hp hi hi' hj lift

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

/-- Generalized Bavard duality on a finite list, including the unbounded case. -/
theorem bavard {G : Type} [Group G] (w : List G) (r : ℝ) :
    (∀ n k : ℕ, Rot.Cost k (w.map (fun x => x^n)).prod →
      (n : ℝ) * r ≤ 2*k + w.length) ↔
      ∃ q : Dual G, QM 1 q ∧ r ≤ (w.map (fun x => q (atom x))).sum := by
  exact Bands.duality

/-- Preservation for the infimum of normalized commutator lengths on elements of finite scl. -/
theorem scl_preserved {G H : Type} [Group G] [Group H] (i : G →* H) (hi : Preserves i)
    (g : G) (hg : (Rot.sclSet g).Nonempty) : Rot.scl (i g) = Rot.scl g := by
  exact Bands.preserved i hi g hg


/-- The finite-presentation step through to the superperfect recipient. Only an
ordinary embedding of the intermediate finitely generated group in a finitely
presented group is required. Perfectness plus Lifts encodes superperfectness. -/
theorem promote {E D J : Type} [Group E] [Group D] [Group J]
    [Group.IsPerfect E] [Group.FG D] [Group.IsFinitelyPresented J] (lift : Lifts E)
    (i : E →* D) (hi : Injective i) (hp : Preserves i) (j : D →* J) (hj : Injective j) :
    ∃ (L : Type) (_ : Group L), Group.IsFinitelyPresented L ∧ Group.IsPerfect L ∧
      Lifts L ∧ ∃ k : E →* L, Injective k ∧ Preserves k := by
  exact Bands.promote lift i hi hp j hj

/-- Without assuming the lifting property of the original perfect subgroup,
one can preserve all quasimorphisms of its superperfect central cover. -/
theorem promote_cover {G H : Type} [Group G] [Group H] [Group.FG G] [Group.IsPerfect G]
    [Group.IsFinitelyPresented H] (j : G →* H) (hj : Injective j) :
    ∃ (U : Type) (_ : Group U), Group.FG U ∧ Group.IsPerfect U ∧ Lifts U ∧
      Nonempty (Central U G) ∧ ∃ (V : Type) (_ : Group V), Group.IsFinitelyPresented V ∧
        Group.IsPerfect V ∧ Lifts V ∧ ∃ k : U →* V, Injective k ∧ Preserves k := by
  exact Bands.promote_cover j hj

end DiagonalAmalgam
