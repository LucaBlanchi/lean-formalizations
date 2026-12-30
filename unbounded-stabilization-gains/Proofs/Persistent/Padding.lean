module

public import Proofs.Gains.Box

/-! Pad a product by binary binomials. Each contributes one independent
coordinate, allowing every residue class of the stable excess. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {i s R M : ℕ} {u v w : Coord} {I : Finset ℕ} {A D E : Label}

structure Padding (I : Finset ℕ) (E : Label) : Prop where
  disjoint : Disjoint (axes I) E
  separate : Set.InjOn (fun u : Coord => u.1) (E : Set Coord)

def actors (I : Finset ℕ) (E : Label) := axes I ∪ E
def glue (p : Label × Label) := p.1 ∪ p.2
def support (I : Finset ℕ) (E : Label) := (all I ×ˢ E.powerset).image glue

namespace Padding
variable (h : Padding I E)
include h

lemma fresh (a : u ∈ E) : u.1 ∉ I := fun t => disjoint_left.mp h.disjoint (mem_axes.mpr t) a

lemma unique (a : u ∈ actors I E) (g : v ∈ actors I E) (l : u.1 = v.1) (d : u ≠ v) : u.1 ∈ I := by
  by_contra! p
  have t := (mem_union.mp a).resolve_left (mt mem_axes.mp p)
  have f := (mem_union.mp g).resolve_left (mt mem_axes.mp (l ▸ p))
  exact d (h.separate t f l)

lemma size : (actors I E).card = 4*I.card+E.card := by
  rw [actors,card_union_of_disjoint h.disjoint,card_axes]

lemma combine (a : A ∈ all I) (d : D ⊆ E) :
    (A ∪ D) ∩ axes I = A ∧ (A ∪ D) ∩ E = D := by
  have sub := (mem_all.mp a).1
  constructor
  · ext u
    rw [mem_inter,mem_union]
    exact ⟨fun p => p.1.resolve_right (fun m => disjoint_left.mp h.disjoint p.2 (d m)),
      fun p => ⟨.inl p,sub p⟩⟩
  ext u
  rw [mem_inter,mem_union]
  exact ⟨fun p => p.1.resolve_left (fun m => disjoint_left.mp h.disjoint (sub m) p.2),
    fun p => ⟨.inr p,d p⟩⟩

lemma inj : Set.InjOn glue (all I ×ˢ E.powerset : Finset _) := by
  rintro ⟨A,D⟩ a ⟨B,F⟩ b e
  have f := h.combine (mem_product.mp a).1 (mem_powerset.mp (mem_product.mp a).2)
  have g := h.combine (mem_product.mp b).1 (mem_powerset.mp (mem_product.mp b).2)
  change A ∪ D = B ∪ F at e
  change (A ∪ D) ∩ axes I = A ∧ (A ∪ D) ∩ E = D at f
  rw [e] at f
  exact Prod.ext (f.1.symm.trans g.1) (f.2.symm.trans g.2)

lemma project (a : i ∈ I) (d : D ⊆ E) : part i (A ∪ D) = part i A := by
  ext k
  have t : (i,k) ∉ D := fun p => h.fresh (d p) a
  simp [t]

lemma bonus_union (d : D ⊆ E) (A : Label) :
    bonus I (A ∪ D) = bonus I A :=
  sum_congr rfl fun _ t => by rw [h.project t d]

lemma member :
    A ∈ support I E ↔ A ⊆ actors I E ∧ ∀ i ∈ I, part i A ∈ patterns := by
  constructor
  · intro l
    obtain ⟨⟨B,F⟩,m,rfl⟩ := mem_image.mp l
    have d : F ⊆ E := mem_powerset.mp (mem_product.mp m).2
    have a : B ∈ all I := (mem_product.mp m).1
    refine ⟨union_subset_union (mem_all.mp a).1 d,fun i hi => ?_⟩
    change part i (B ∪ F) ∈ _
    rw [h.project hi d]
    exact (mem_all.mp a).2 _ hi
  rintro ⟨l,m⟩
  have p : A ∩ axes I ∈ all I := by
    refine mem_all.mpr ⟨inter_subset_right,fun i hi => ?_⟩
    have e : part i (A ∩ axes I) = part i A := by ext k;simp [hi]
    rw [e];exact m i hi
  refine mem_image.mpr ⟨(A ∩ axes I,A ∩ E),mem_product.mpr ⟨p,mem_powerset.mpr inter_subset_right⟩,?_⟩
  change (A ∩ axes I) ∪ (A ∩ E) = A
  unfold actors at l;rw [←inter_union_distrib_left,inter_eq_left.mpr l]

lemma valid (a : A ∈ support I E) (p : u ∈ A) (q : v ∈ A) (d : u ≠ v) :
    Compatible u v := by
  obtain ⟨sub,ok⟩ := h.member.mp a
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  by_cases e : i = j
  · subst j
    have hi := h.unique (sub p) (sub q) rfl d
    exact .inr (valid_pattern _ (ok _ hi) _ (mem_part.mpr p) _ (mem_part.mpr q)
      (by intro eq;exact d (by rw [eq])))
  exact .inl e

lemma all_small (l : A ⊆ actors I E)
    (g : ∀ i ∈ I, part i A ∈ patterns) : A ∈ support I E := h.member.mpr ⟨l,g⟩

lemma single (l : u ∈ actors I E) : {u} ∈ support I E := by
  refine h.all_small (singleton_subset_iff.mpr l) (fun _ _ => ?_)
  rw [part_single]
  split <;> simp

lemma pair (l : u ∈ actors I E) (g : v ∈ actors I E) (d : Compatible u v) :
    {u,v} ∈ support I E := by
  refine h.all_small (insert_subset l (singleton_subset_iff.mpr g)) (fun _ _ => ?_)
  rw [part_insert,part_single]
  split_ifs with a t <;> first | simp | skip
  exact pair_pattern (d.resolve_left (not_not.mpr (a.trans t.symm)))

lemma triple (p : u ∈ actors I E) (q : v ∈ actors I E) (l : w ∈ actors I E)
    (d : u.1 ≠ v.1) (f : v.1 ≠ w.1) (g : u.1 ≠ w.1) : {u,v,w} ∈ support I E := by
  refine h.all_small (insert_subset p (insert_subset q (singleton_subset_iff.mpr l))) (fun _ _ => ?_)
  rw [part_insert,part_insert,part_single]
  split_ifs <;> first | omega | simp

end Padding
end ChainLengths.Gains
