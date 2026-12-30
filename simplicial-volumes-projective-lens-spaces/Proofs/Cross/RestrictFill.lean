module

public import Proofs.Cross.Good

/-! A top-dimensional filling on a union restricts across a lower-dimensional overlap. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {a b : Sc A X n}

lemma Cover.restrict_fill (p : Cover U V) (q : High A (U ∩ V) n)
    (u : Inside U a) (v : Inside V b) (e : Cycle a)
    (t : Fills (U ∪ V) (a-b)) : Fills U a := by
  obtain ⟨z,h,j⟩ := t
  obtain ⟨k,g⟩ := (p.small h).exists
  obtain ⟨x,y,hx,hy,f⟩ := split_small g
  have r : iterate k a - bd x = iterate k b + bd y := by
    have d := bd_iterate k z
    rw [f,map_add,j,map_sub] at d
    rw [sub_eq_iff_eq_add]
    exact (sub_eq_iff_eq_add.mp d.symm).trans (by abel)
  have w : Inside (U ∩ V) (iterate k a - bd x) :=
    inside_inter ((inside_iterate u k).sub (inside_bd hx)) (by
      rw [r];exact (inside_iterate v k).add (inside_bd hy))
  obtain ⟨c,m,l⟩ := q _ w ((e.iterate k).sub (cycle_bd _))
  have g : Fills U (iterate k a) := ⟨c+x,(inside_mono m Set.inter_subset_left).add hx,
    by rw [map_add,l,sub_add_cancel]⟩
  simpa using (iterate_fill u e k).add g

lemma Cover.restrict_single (p : Cover U V) (q : High A (U ∩ V) n)
    (u : Inside U a) (e : Cycle a) (t : Fills (U ∪ V) a) : Fills U a :=
  p.restrict_fill q u (inside_zero _) e (by simpa using t)

lemma direct_split (u : IsOpen U) (v : IsOpen V) (d : Disjoint U V)
    {z : Sc A X (n+1)} (e : Inside (U ∪ V) z) :
    ∃ a b, Inside U a ∧ Inside V b ∧ z = a-b := by
  have := contract n
  have q : Carries (Small U V) z := by
    intro x h
    have l := (isPreconnected_range x.continuous).subset_or_subset u v d
      (Set.range_subset_iff.mpr (e x h))
    exact l.imp Set.range_subset_iff.mp Set.range_subset_iff.mp
  obtain ⟨x,y,g,h,f⟩ := split_small q
  exact ⟨x,-y,g,by simpa using h.smul (-1:A),by rwa [sub_neg_eq_add]⟩

lemma separate_zero (d : Disjoint U V) {z : Sc A X (n+1)} (e : Inside U z)
    (g : Inside V z) : z = 0 := by
  have t := inside_inter e g
  rw [Set.disjoint_iff_inter_eq_empty.mp d] at t
  exact no_chain t

lemma fill_disjoint (u : IsOpen U) (v : IsOpen V) (d : Disjoint U V)
    {x y : Sc A X (n+1)} (hx : Inside U x) (hy : Inside V y)
    (g : Fills (U ∪ V) (x-y)) : Fills U x ∧ Fills V y := by
  obtain ⟨z,h,t⟩ := g
  obtain ⟨a,b,c,e,rfl⟩ := direct_split u v d h
  rw [map_sub] at t
  have e₁ : bd a - x = bd b - y := by rw [sub_eq_iff_eq_add.mp t];abel
  have f := separate_zero d ((inside_bd c).sub hx) (e₁.symm ▸ ((inside_bd e).sub hy))
  exact ⟨⟨a,c,sub_eq_zero.mp f⟩,⟨b,e,sub_eq_zero.mp (e₁.symm.trans f)⟩⟩

end CyclicBar.Geo
