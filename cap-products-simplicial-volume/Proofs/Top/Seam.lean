module

public import Proofs.Top.Mayer

/-! When the intersection has two separated parts and one is a retract, projection to the other detects classes in the Mayer–Vietoris kernel. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

variable {D E : Set X} {d : ℕ}

structure Apart (D E : Set X) : Prop where
  opens : ∃ A B, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ D ⊆ A ∧ E ⊆ B

namespace Apart
variable (p : Apart D E)
include p

lemma disjoint : Disjoint D E := by
  obtain ⟨_,_,_,_,t,u,v⟩ := p.opens
  exact Disjoint.mono u v t

lemma small {x : Sing X m} (t : Within (D ∪ E) x) : Small D E x := by
  obtain ⟨A,B,a,b,w,f,g⟩ := p.opens
  have := contract m
  have conn := isPreconnected_range (run x).continuous
  have sub : Set.range (run x) ⊆ A ∪ B := by
    rintro _ ⟨z,rfl⟩
    exact (t z).imp (fun h => f h) (fun h => g h)
  rcases conn.subset_or_subset a b w sub with h|h
  · exact .inl fun z => (t z).resolve_right (fun k =>
      Set.disjoint_left.mp w (h (Set.mem_range_self z)) (g k))
  exact .inr fun z => (t z).resolve_left (fun k =>
    Set.disjoint_left.mp w (f k) (h (Set.mem_range_self z)))

lemma split {c : Sc X m} (t : Inside (D ∪ E) c) (h : Cycle c) :
    ∃ a b, Inside D a ∧ Inside E b ∧ Cycle a ∧ c = a+b := by
  obtain ⟨a,b,u,v,e⟩ := split_small (t.mono (fun _ q => p.small q))
  refine ⟨a,b,u,v,?_,e⟩
  subst c
  cases m with
  | zero => trivial
  | succ m =>
    change bd (a+b) = 0 at h
    rw [map_add,flip] at h
    change bd a = 0
    ext x
    by_contra l
    have r := Finsupp.mem_support_iff.mpr (show bd a x ≠ 0 from l)
    have s := inside_bd u _ r (StdSimplex.single 0)
    rw [h] at r
    exact Set.disjoint_left.mp p.disjoint s (inside_bd v _ r _)

end Apart

structure Seam (U V D E : Set X) where
  inter : U ∩ V = D ∪ E
  apart : Apart D E
  retract : Retract U E

namespace Seam
variable (q : Seam U V D E)
include q

lemma project {a b : Sc X m} (h : Fills U (a+b)) (t : Inside E b) (f : Fills D a) :
    Fills (U ∩ V) (a+b) := by
  have p : D ∪ E ⊆ U := by rw [←q.inter];exact Set.inter_subset_left
  have u := f.mono (Set.subset_union_left.trans p)
  have v := q.retract.transfer (Set.subset_union_right.trans p) t
    (Fills.cancel (by rw [add_comm];exact h) u)
  rw [q.inter]
  exact (f.mono Set.subset_union_left).add (v.mono Set.subset_union_right)

lemma bound (h : TopBound D d) : KernelBound U V d := by
  constructor
  · intro z y a b r s u v
    rw [q.inter] at a b
    obtain ⟨c,f,t,w,e,rfl⟩ := q.apart.split a r
    obtain ⟨c',f',t',w',e',rfl⟩ := q.apart.split b s
    rcases h.thin _ _ t t' e e' with g|g|g
    · exact .inl (q.project u w g)
    · exact .inr (.inl (q.project v w' g))
    right;right
    rw [add_add_add_comm]
    exact q.project (by rw [add_add_add_comm];exact u.add v) (w.add w') g
  intro m l z a r u
  rw [q.inter] at a
  obtain ⟨c,f,t,w,e,rfl⟩ := q.apart.split a r
  exact q.project u w (h.high m l c t e)

end Seam

end CapVolume.Top
