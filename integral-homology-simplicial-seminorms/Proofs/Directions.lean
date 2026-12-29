module

public import Proofs.Amalgam
public import Mathlib.Tactic.Group

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

variable {G : Type} [Group G] {P : Bool → Subgroup G} {x y u v r : G} {i : Bool}

def Trail (P : Bool → Subgroup G) (i : Bool) (x : G) := x ∈ mid P ∨ Start P i x

theorem head (hx : x ∈ P i) (hn : x ∉ mid P) (hy : Trail P (!i) y) : Start P i (x*y) := by
  rcases hy with h|h
  · exact (Start.one hx hn).right h
  · exact .more hx hn h

theorem FreePair.opposite (hp : FreePair P) (hx : Start P i x) : ¬ Start P (!i) x := by
  induction hx with
  | @one i x h n =>
    intro h'
    have h₀ := Start.more ((P i).inv_mem h) (mt (mid P).inv_mem_iff.mp n) h'
    exact hp.nontrivial h₀ (by simp)
  | @more i x y h n _ ih =>
    intro h'
    apply ih
    rw [Bool.not_not]
    simpa using Start.more ((P i).inv_mem h) (mt (mid P).inv_mem_iff.mp n) h'

theorem FreePair.disjoint (hp : FreePair P) (hx : Start P true x) (ht : Trail P false x) : False := by
  rcases ht with h|h
  · exact hp.nontrivial hx h
  · exact hp.opposite hx h

theorem FreePair.outside (hp : FreePair P) (hx : Start P true x) : x ∉ P false :=
  fun h => hp.opposite hx (.one h (hp.nontrivial hx))

theorem FreePair.split (hp : FreePair P) (x : G) : Trail P false x ∨ Start P true x := by
  rcases hp.full x with h|⟨(_|_),h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

/-- Decomposition by the first leaf on the path from the base vertex. -/
structure Far (P : Bool → Subgroup G) (x u v r : G) : Prop where
  center : u ∈ P false
  leaf : v ∈ P true
  remote : v ∉ mid P
  tail : Trail P false r
  factor : x = u * v * r

theorem Far.outside (hx : Far P x u v r) (hp : FreePair P) : x ∉ P false := by
  rw [hx.factor,mul_assoc]
  exact mt ((P false).mul_mem_cancel_left hx.center).mp
    (hp.outside (head hx.leaf hx.remote hx.tail))

theorem Start.first {z : G} (h : Start P true z) :
    ∃ b t, b ∈ P true ∧ b ∉ mid P ∧ Trail P false t ∧ z=b*t := by
  cases h with
  | one hb hn => exact ⟨z,1,hb,hn,.inl (mid P).one_mem,(mul_one z).symm⟩
  | more hb hn ht => exact ⟨_,_,hb,hn,.inr ht,rfl⟩

theorem FreePair.far (hp : FreePair P) (hx : x ∉ P false) : ∃ a b t, Far P x a b t := by
  suffices ∃ a z, a ∈ P false ∧ Start P true z ∧ x=a*z by
    obtain ⟨a,z,ha,hz,rfl⟩ := this
    obtain ⟨b,t,hb,hn,ht,h⟩ := hz.first
    exact ⟨a,b,t,ha,hb,hn,ht,by rw [h,mul_assoc]⟩
  rcases hp.split x with (h|h)|h
  · exact (hx h.1).elim
  · cases h with
    | one ha => exact (hx ha).elim
    | more ha _ ht => exact ⟨_,_,ha,ht,rfl⟩
  · exact ⟨1,_,(P false).one_mem,h,(one_mul x).symm⟩

theorem Far.unique {a b s : G} (hx : Far P x u v r) (hy : Far P x a b s)
    (hp : FreePair P) : u⁻¹*a ∈ mid P ∧ v⁻¹*(u⁻¹*a)*b ∈ mid P := by
  have he : r = v⁻¹ * ((u⁻¹*a)*(b*s)) := by
    calc
      _ = v⁻¹ * (u⁻¹ * x) := by rw [hx.factor]; group
      _ = _ := by rw [hy.factor]; group
  have hd : u⁻¹*a ∈ mid P := by
    by_contra hn
    have hu := (P false).mul_mem ((P false).inv_mem hx.center) hy.center
    have hs := head hy.leaf hy.remote hy.tail
    have hm := Start.more hu hn hs
    apply hp.disjoint _ hx.tail
    rw [he]
    exact .more ((P true).inv_mem hx.leaf) (mt (mid P).inv_mem_iff.mp hx.remote) hm
  refine ⟨hd,?_⟩
  by_contra hn
  have hv := (P true).mul_mem ((P true).mul_mem ((P true).inv_mem hx.leaf) hd.2) hy.leaf
  apply hp.disjoint _ hx.tail
  rw [he,← mul_assoc,← mul_assoc]
  exact head hv hn hy.tail

/-- If the new centre is not immediately across the leaf, looking back
from it gives the same direction for the entire opposite half-tree. -/
theorem Start.back (h : Start P i r) (hr : r ∉ P false) :
    ∃ u v, ∀ z, Trail P (!i) z → ∃ t, Far P (r⁻¹*z) u v t := by
  induction h with
  | @one i x hx hn =>
    cases i
    · exact (hr hx).elim
    · exact ⟨1,x⁻¹,fun z hz => ⟨z,(P false).one_mem,(P true).inv_mem hx,
        mt (mid P).inv_mem_iff.mp hn,hz,by rw [one_mul]⟩⟩
  | @more i x y hx hn hy ih =>
    by_cases h : y ∈ P false
    · cases i
      · have : x*y ∈ P false := (P false).mul_mem hx h
        exact (hr this).elim
      · exact ⟨y⁻¹,x⁻¹,fun z hz => ⟨z,(P false).inv_mem h,(P true).inv_mem hx,
          mt (mid P).inv_mem_iff.mp hn,hz,by rw [mul_inv_rev]⟩⟩
    obtain ⟨u,v,huv⟩ := ih h
    refine ⟨u,v,fun z hz => ?_⟩
    rw [mul_inv_rev,mul_assoc]
    apply huv
    rw [Bool.not_not]
    exact .inr (head ((P i).inv_mem hx) (mt (mid P).inv_mem_iff.mp hn) hz)

end ZeroSeminorm.Diagonal.Amalgam
