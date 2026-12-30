module

public import Proofs.Disc.Width

/-! Direct comparison of relative generators and boundary generators. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {z : Sc A (Disc r) 5} {y : Sc A (Odd r 1) 4}

lemma rim_cycle (h : bd z = push (rim r) y) : Cycle y := by
  obtain ⟨g,u,_⟩ := push_left A 3 (rim_inj r)
  change bd y = 0
  rw [←u (bd y),←bd_push,←h,bd_bd,map_zero]

lemma rim_iff (h : bd z = push (rim r) y) : RimFills z ↔ Fills Set.univ y := by
  constructor
  · rintro ⟨w,c,_,e⟩
    obtain ⟨g,u,_⟩ := push_left A 4 (rim_inj r)
    refine ⟨w,inside_univ _,?_⟩
    have q := congrArg (bd (A:=A)) e
    rw [bd_bd,map_sub,h,bd_push,eq_comm,sub_eq_zero] at q
    exact ((u _).symm.trans (congrArg g q.symm)).trans (u _)
  rintro ⟨w,_,e⟩
  refine ⟨w,disc_high A r (by decide : 4+1 ≠ 3) _ (inside_univ _) ?_⟩
  change bd _ = 0
  rw [map_sub,h,bd_push,e,sub_self]

lemma DiscBasis.iff : DiscBasis z ↔ RelativeBasis z := by
  constructor
  · rintro ⟨c,f,e⟩
    refine ⟨⟨c,e⟩,?_,?_⟩
    · rintro w ⟨y,h⟩
      obtain ⟨t,g⟩ := f.2.2.1 _ (inside_univ _) (rim_cycle h)
      exact ⟨t,(rim_iff (by rw [map_sub,map_smul,h,e,map_sub,map_smul])).mpr g⟩
    intro t h
    apply f.2.2.2
    exact (rim_iff (by rw [map_smul,e,map_smul])).mp h
  rintro ⟨⟨c,e⟩,v,w⟩
  refine ⟨c,⟨inside_univ _,rim_cycle e,?_,?_⟩,e⟩
  · intro y _ f
    obtain ⟨z,_,u⟩ := disc_high A r (by decide : 3+1 ≠ 3) _ (inside_univ _) (f.push (rim r))
    obtain ⟨t,g⟩ := v z ⟨_,u⟩
    exact ⟨t,(rim_iff (by rw [map_sub,map_smul,u,e,map_sub,map_smul])).mp g⟩
  intro t h
  exact w t ((rim_iff (by rw [map_smul,e,map_smul])).mpr h)


end CyclicBar.Geo
