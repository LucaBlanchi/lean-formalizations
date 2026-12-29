module

public import Proofs.Paths

@[expose] public noncomputable section

namespace FoxPolytopes

open Classical

variable {A H : Type} [Group A] [CommGroup H]

def gaps : List (A × Bool) → List A
  | [] => []
  | (a,_)::l => tailGaps a a l

def sign (b : Bool) : ℤ := if b then 1 else -1

def total {X : Type} (l : List (X × Bool)) := (l.map (fun p => sign p.2)).sum

def tagged {X : Type} (β : X) (p : X × Bool) := (p.2 = false ↔ p.1 = β)

def prescribes (π : A →* H) (V : Finset H) (l : List (A × Bool)) :=
  15 ≤ l.length ∧ (oriented (gaps l)).Nodup ∧ total l = 1 ∧
  (∀ v, v ∈ V ↔ ∃ p ∈ l, π p.1 = v) ∧
  ∃ β : H, ∀ p ∈ l, tagged β (project π p)

section
omit [CommGroup H]
lemma pairs_length (β : H) (l : List H) : (pairs β l).length = 2*l.length := by
  induction l <;> simp [pairs, *]; omega

lemma pairs_total (β : H) (l : List H) : total (pairs β l) = 0 := by
  induction l with
  | nil => simp [total,pairs]
  | cons p l ih =>
    unfold total at *
    simp [pairs,sign] at *
    exact ih

lemma pairs_signs {β : H} {l : List H} (hl : β ∉ l) (p : H × Bool) (hp : p ∈ pairs β l) :
    tagged β p := by
  induction l with
  | nil => simp [pairs] at hp
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at hl
    simp only [pairs,List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · simp [tagged]
    · simp [tagged,Ne.symm hl.1]
    exact ih hl.2 hp

lemma pairs_support (β v : H) (l : List H) :
    (∃ p ∈ pairs β l, p.1=v) ↔ (v=β ∧ l≠[]) ∨ v ∈ l := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    rw [pairs]
    simp only [List.mem_cons,Ne,show (x::l=[]) = False by simp,not_false_eq_true,and_true]
    constructor
    · rintro ⟨p,h,rfl⟩
      rcases h with rfl|rfl|h
      · exact .inl rfl
      · exact .inr (.inl rfl)
      rcases ih.mp ⟨p,h,rfl⟩ with e | e
      · exact .inl e.1
      · exact .inr (.inr e)
    · rintro (rfl|rfl|h)
      · exact ⟨_,.inl rfl,rfl⟩
      · exact ⟨_,.inr (.inl rfl),rfl⟩
      obtain ⟨p,hp,e⟩ := ih.mpr (.inr h)
      exact ⟨p,.inr (.inr hp),e⟩

end

theorem labels [IsMulTorsionFree H] {π : A →* H} (L : Lifts π)
    (V : Finset H) (hV : 2 ≤ V.card) : ∃ l, prescribes π V l := by
  obtain ⟨α,hα,β,hβ,ha⟩ := Finset.one_lt_card.mp hV
  let l := (V.erase β).toList ++ List.replicate 5 α
  have he (v : H) : v ∈ l ↔ v ∈ V ∧ v ≠ β := by
    simp only [l,List.mem_append,Finset.mem_toList,Finset.mem_erase,List.mem_replicate]
    constructor
    · rintro (h|⟨_,rfl⟩)
      · exact ⟨h.2,h.1⟩
      · exact ⟨hα,ha⟩
    · exact fun h => .inl ⟨h.2,h.1⟩
  have hl : β ∉ l := fun h => (he β |>.mp h).2 rfl
  obtain ⟨z,rfl⟩ := L.onto α
  obtain ⟨u,hu,hs⟩ := L.path [] z z β ha ha l hl
  refine ⟨(z,true)::u,?_,hs.1,?_,?_,β,?_⟩
  · have := congrArg List.length hu
    simp [pairs_length,l] at this
    simp; omega
  · have := congrArg total hu
    rw [pairs_total] at this
    simp only [total,List.map_map,Function.comp_def,project] at this
    simp only [total,List.map_cons,List.sum_cons,this,add_zero]; rfl
  · intro v
    have e : (∃ p ∈ u, π p.1=v) ↔ (v=β ∨ v ∈ l ++ [π z,π z]) := by
      have hh := pairs_support β v (l ++ [π z,π z])
      rw [← hu] at hh
      simpa [List.mem_map,project,or_and_right,exists_or] using hh
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,e,List.mem_append,
      he,List.not_mem_nil,or_false,or_self]
    grind
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [tagged,project,ha]
    apply pairs_signs (l:=l ++ [π z,π z]) (by simp [hl,Ne.symm ha])
    rw [← hu]
    exact List.mem_map_of_mem hp

end FoxPolytopes
