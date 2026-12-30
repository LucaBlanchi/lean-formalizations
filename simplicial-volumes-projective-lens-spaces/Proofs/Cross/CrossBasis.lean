module

public import Proofs.Cross.Edge

/-! A basis in top degree for the product, and two support contractions. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Orientation
variable {z : Sc A X (m+1)} (o : Orientation z)

lemma snip_lift {y : Sc A Y (n+2)} (g : Basis Set.univ y) (T : Attach z) :
    Basis Set.univ (o.snip (n+1) (T.give _ y)) := by
  apply g.replace _ (o.snip_preserves T g.2.1)
  apply (o.probe Y).cycle
  change bd _ = 0
  rw [T.comm,show bd y = 0 from g.2.1,map_zero,smul_zero]

include o
lemma cross_basis (l : 0 < m)
    (h : ∀ i, m+1 < i → High A (Set.univ : Set X) i)
    (t : Depth (n+2) (Set.univ : Set Y))
    {y : Sc A Y (n+2)} (g : Basis Set.univ y) :
    Basis Set.univ (joinChains (m+n+2) z y) := by
  have b := o.snip_lift g (addFirst o.basis.2.1)
  let c := joinChains (m+n+2) z y
  have q : Basis Set.univ (o.snip (n+1) c) := b
  have e : Cycle c := join_cycle z y rfl o.basis.2.1 g.2.1
  refine ⟨inside_univ _,e,?_,?_⟩
  · intro w _ f
    obtain ⟨a,u⟩ := q.2.2.1 _ (inside_univ _) ((o.probe Y).cycle f)
    refine ⟨a,o.snip_detect l h t ?_ ?_⟩
    · change bd (w-a • c) = 0
      rw [map_sub,map_smul,show bd w = 0 from f,show bd c = 0 from e,smul_zero,sub_zero]
    rw [map_sub,map_smul];exact u
  intro a u
  apply q.2.2.2
  rw [←map_smul]
  exact (o.probe Y).fills (S:=Set.univ) u

lemma snip_move {y : Sc A Y (n+2)} (g : Basis Set.univ y) (T : Attach z)
    {w : Sc A (X × Y) (m+n+2)} {a : A} (u : IsUnit a) (e : Cycle w)
    (h : Fills Set.univ (w-a • T.give _ y)) : Basis Set.univ (o.snip (n+1) w) := by
  apply ((o.snip_lift g T).mul u).replace ((o.probe Y).cycle e)
  change Fills Set.univ (o.snip (n+1) w - a • o.snip (n+1) (T.give _ y))
  rw [←map_smul,←map_sub]
  exact (o.probe Y).fills (S:=Set.univ) h

lemma narrow_left {y : Sc A Y (n+2)} (g : Basis Set.univ y)
    {w : Sc A (X × Y) (m+n+2)} {a : A} (u : IsUnit a) (e : Cycle w)
    (h : Fills Set.univ (w-a • joinChains _ z y)) :
    ∃ c : Sc A Y (n+2), Basis Set.univ c ∧ c.support.card ≤ w.support.card :=
  ⟨_,o.snip_move g (addFirst o.basis.2.1) u e h,o.snip_width _⟩

lemma narrow_right {y : Sc A Y (n+2)} (g : Basis Set.univ y)
    {w : Sc A (Y × X) (m+n+2)} {a : A} (u : IsUnit a) (e : Cycle w)
    (h : Fills Set.univ (w-a • joinChains _ y z)) :
    ∃ c : Sc A Y (n+2), Basis Set.univ c ∧ c.support.card ≤ w.support.card := by
  let s := (-1:A)^(m*(n+1))
  have v : IsUnit s := (isUnit_neg_one.pow _)
  refine ⟨_,o.snip_move g (addLast o.basis.2.1) (u.mul v) (e.push (flipD Y X)) ?_,
    (o.snip_width _).trans (card_push _ _)⟩
  have q := push_fills (flipD Y X) h
  rw [map_sub,map_smul] at q
  change Fills Set.univ (_ - (a*s) • s • push _ (joinChains (m+n+2) y z))
  rw [smul_smul,mul_assoc,show s*s = 1 from sign_sq _ _,mul_one]
  exact q

end Orientation

end CyclicBar.Geo
