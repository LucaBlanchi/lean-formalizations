module

public import Proofs.Top.Cover

/-! The boundary in the overlap detects whether a high-dimensional cycle fills. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

lemma split_small {c : Sc X m} (h : Carries (Small U V) c) :
    ∃ a b, Inside U a ∧ Inside V b ∧ c = a+b := by
  let a := c.filter (Within U)
  let b := c.filter (fun x => ¬Within U x)
  refine ⟨a,b,?_,?_,?_⟩
  · intro x hx
    rw [show a = c.filter (Within U) from rfl,Finsupp.support_filter] at hx
    exact (mem_filter.mp hx).2
  · intro x hx
    rw [show b = c.filter (fun x => ¬Within U x) from rfl,Finsupp.support_filter] at hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact (h _ m).resolve_left e
  ext x
  simp [a,b]

structure Cut (U V : Set X) (c : Sc X (m+1)) (z : Sc X m) : Prop where
  inside : Inside (U ∩ V) z
  cycle : Cycle z
  bounds : Fills U z
  witness : ∃ a b, Inside U a ∧ Inside V b ∧ bd a = z ∧ bd b = z ∧ Fills (U ∪ V) (c+(a+b))

variable {c d : Sc X (m+1)} {z y : Sc X m}

lemma Cover.cut (p : Cover U V) (h : Inside (U ∪ V) c) (e : Cycle c) :
    ∃ z, Cut U V c z := by
  obtain ⟨k,g⟩ := (p.small h).exists
  obtain ⟨a,b,t,u,f⟩ := split_small g
  have eq := e.iterate k
  change bd (iterate k c) = 0 at eq
  rw [f,map_add,flip] at eq
  refine ⟨bd a,inside_inter (inside_bd t) (eq.symm ▸ inside_bd u),cycle_bd _,⟨a,t,rfl⟩,
    a,b,t,u,rfl,eq.symm,?_⟩
  rw [←f]
  exact iterate_fill h e _

namespace Cut

lemma add (p : Cut U V c z) (q : Cut U V d y) : Cut U V (c+d) (z+y) := by
  obtain ⟨a,b,t,u,f,g,k⟩ := p.witness
  obtain ⟨a',b',t',u',f',g',k'⟩ := q.witness
  refine ⟨p.inside.add q.inside,p.cycle.add q.cycle,p.bounds.add q.bounds,
    a+a',b+b',t.add t',u.add u',by rw [map_add,f,f'],by rw [map_add,g,g'],?_⟩
  have w := k.add k'
  convert w using 1
  abel

lemma fill (p : Cut U V c z) (a : High U (m+1)) (b : High V (m+1))
    (h : Fills (U ∩ V) z) : Fills (U ∪ V) c := by
  obtain ⟨u,v,t,k,f,g,r⟩ := p.witness
  obtain ⟨w,hw,q⟩ := h
  have fu := a (u+w) (t.add (inside_mono hw Set.inter_subset_left))
    (show bd (u+w) = 0 by rw [map_add,f,q,twice])
  have fv := b (v+w) (k.add (inside_mono hw Set.inter_subset_right))
    (show bd (v+w) = 0 by rw [map_add,g,q,twice])
  apply r.cancel
  have sum := (fu.mono (Set.subset_union_left (t:=V))).add (fv.mono Set.subset_union_right)
  rwa [add_add_add_comm,twice,add_zero] at sum

end Cut

end CapVolume.Top
