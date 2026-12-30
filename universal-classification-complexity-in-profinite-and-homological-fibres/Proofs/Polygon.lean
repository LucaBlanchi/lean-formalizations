module

public import Proofs.Separating

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open FreeGroup
variable {Y : Type}

abbrev Piece (Y : Type) := FreeGroup (Y ⊕ Y)

def x (i : Y) : Piece Y := of (.inl i)
def y (i : Y) : Piece Y := of (.inr i)
def handle (i : Y) := x i * y i * (x i)⁻¹ * (y i)⁻¹

def rim (l : List Y) := (l.map handle).prod

def square (i : Y) : List ((Y ⊕ Y) × Bool) :=
  [(.inl i,true),(.inr i,true),(.inl i,false),(.inr i,false)]

def polygon (l : List Y) := l.flatMap square

lemma rim_cons (i : Y) (l : List Y) : rim (i::l) = handle i * rim l := by simp [rim]

lemma rim_append (l l' : List Y) : rim (l ++ l') = rim l * rim l' := by simp [rim]

lemma polygon_mk (l : List Y) : mk (polygon l) = rim l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [rim_cons,← ih,polygon,List.flatMap_cons,← mul_mk]
    rfl

lemma polygon_last (l : List Y) {z : (Y ⊕ Y) × Bool} (h : (polygon l).getLast? = some z) :
    ∃ i, z = (Sum.inr i,false) := by
  induction l with
  | nil => cases h
  | cons i l ih =>
    change (square i ++ polygon l).getLast? = _ at h
    rw [List.getLast?_append] at h
    cases he : (polygon l).getLast? with
    | none => rw [he] at h; exact ⟨i,(Option.some.inj h).symm⟩
    | some a => rw [he] at h; exact ih (he.trans h)

lemma polygon_first (l : List Y) {z : (Y ⊕ Y) × Bool} (h : (polygon l).head? = some z) :
    ∃ i, z = (Sum.inl i,true) := by
  cases l with
  | nil => cases h
  | cons i l => exact ⟨i,(Option.some.inj h).symm⟩

lemma polygon_reduced (l : List Y) : IsReduced (polygon l) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons i l ih =>
    change IsReduced (square i ++ polygon l)
    refine List.IsChain.append ?_ ih ?_
    · simp [square]
    intro a ha b hb
    obtain ⟨j,rfl⟩ := polygon_first l hb
    have e : a = (Sum.inr i,false) := (Option.some.inj ha).symm
    rw [e]
    simp

lemma polygon_cyclic (l : List Y) : IsCyclicallyReduced (polygon l) := by
  refine ⟨polygon_reduced _,?_⟩
  intro a ha b hb
  obtain ⟨i,rfl⟩ := polygon_last l ha
  obtain ⟨j,rfl⟩ := polygon_first l hb
  simp

lemma polygon_nodup (l : List Y) (hl : l.Nodup) : (polygon l).Nodup := by
  induction l with
  | nil => simp [polygon]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    refine List.Nodup.append ?_ (ih hl.2) ?_
    · simp [square]
    intro a ha hb
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hb
    have hn : i ≠ j := fun e => hl.1 (e.symm ▸ hj)
    simp [square] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [square,hn] at h

lemma inverse_cyclic {α : Type} {u : List (α × Bool)} (hu : IsCyclicallyReduced u) :
    IsCyclicallyReduced (invRev u) := by
  have h : IsReduced (u ++ u) := List.IsChain.append hu.1 hu.1 hu.2
  have hi := mirror_reduced h
  rw [invRev_append,FreeGroup.IsReduced,List.isChain_append] at hi
  exact ⟨hi.1,hi.2.2⟩

lemma inverse_nodup {α : Type} {u : List (α × Bool)} (hu : u.Nodup) :
    (invRev u).Nodup := by
  rw [invRev,List.nodup_reverse]
  apply List.Nodup.map _ hu
  rintro ⟨x,p⟩ ⟨y,q⟩ h
  cases p <;> cases q <;> simp_all

lemma boundary (l : List Y) (hl : l.Nodup) (hne : l ≠ []) : Nonempty (Boundary (rim l)) := by
  have hn : polygon l ≠ [] := by cases l <;> simp_all [polygon,square]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp hn)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hn)
  obtain ⟨i,rfl⟩ := polygon_first l ha
  obtain ⟨j,rfl⟩ := polygon_last l hb
  refine ⟨?_⟩
  refine ⟨fun t => if t then invRev (polygon l) else polygon l,
    fun t => if t then (Sum.inr j,true) else (Sum.inl i,true),?_,?_,?_,?_,?_⟩
  · intro t; cases t; exact ha; exact mirror_head.mpr hb
  · intro t; cases t <;> simp
  · intro t; cases t; exact polygon_nodup _ hl; exact inverse_nodup (polygon_nodup _ hl)
  · intro t; cases t; exact polygon_cyclic _; exact inverse_cyclic (polygon_cyclic _)
  · intro t; cases t; exact polygon_mk _
    exact (inv_mk.symm.trans (congrArg Inv.inv (polygon_mk _)))

end ProfiniteFibres.Surface
