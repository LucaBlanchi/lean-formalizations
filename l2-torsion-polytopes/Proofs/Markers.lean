module

public import Proofs.Syllables

@[expose] public noncomputable section

namespace FoxPolytopes

open List

variable {A : Type} [Group A]

def occurs (w u : List (Syll A)) := w ~r u ∨ dual w ~r u

lemma occurs.rotate {w u : List (Syll A)} (h : occurs w u) (n : ℕ) :
    occurs w (u.rotate n) :=
  h.imp (·.trans ⟨n,rfl⟩) (·.trans ⟨n,rfl⟩)

lemma dual_marks (w : List (Syll A)) : marks (dual w) = (marks w).reverse.map (·⁻¹) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [marks,dual,mark,invert] at ih ⊢ <;> exact ih

lemma oriented_perm (l : List A) : oriented l ~ l ++ l.reverse.map (·⁻¹) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [oriented,List.reverse_cons,List.map_append,List.map_singleton,
      List.cons_append,← List.append_assoc]
    exact .cons _ ((ih.cons _).trans (List.perm_append_singleton _ _).symm)

lemma all_marked {l : List (A × Bool)} (hd : (oriented (gaps l)).Nodup) :
    (marks (cycle l) ++ marks (dual (cycle l))).Nodup := by
  rw [dual_marks,marks_cycle]
  exact (oriented_perm _).nodup_iff.mp hd

omit [Group A] in
lemma in_marks (a : A) (w : List (Syll A)) : a ∈ marks w ↔ Sum.inl a ∈ w := by
  induction w with
  | nil => simp [marks]
  | cons p w ih => cases p <;> simp [marks,mark] at ih ⊢

omit [Group A] in
lemma rotated_marks {w u : List (Syll A)} (hu : w ~r u) (hw : (marks w).Nodup) :
    (marks u).Nodup := by
  exact (hu.perm.flatMap (f:=mark) (g:=mark) (fun _ _ => .refl _)).nodup_iff.mp hw

omit [Group A] in
lemma head_unique {w u v : List (Syll A)} (h : (marks w).Nodup) (hu : w ~r u) (hv : w ~r v)
    (a : A) (eu : u.head? = some (Sum.inl a)) (ev : v.head? = some (Sum.inl a)) :
    u = v := by
  obtain ⟨n,rfl⟩ := hu.symm.trans hv
  obtain _ | ⟨s,u⟩ := u
  · contradiction
  simp at eu
  subst s
  rw [← List.rotate_mod] at ev ⊢
  let k := n % (Sum.inl a :: u).length
  have hk : k < (Sum.inl a :: u).length := Nat.mod_lt _ (by simp)
  rw [List.head?_rotate hk] at ev
  change _ = (Sum.inl a :: u).rotate k
  cases h' : k with
  | zero => simp
  | succ j =>
    change (Sum.inl a :: u)[k]? = _ at ev
    rw [h',List.getElem?_cons_succ] at ev
    have H := rotated_marks hu h
    change (a :: marks u).Nodup at H
    exact False.elim ((List.nodup_cons.mp H).1 ((in_marks _ _).mpr
      (List.mem_iff_getElem?.mpr ⟨j,ev⟩)))

lemma head_disjoint {w u v : List (Syll A)}
    (h : (marks w ++ marks (dual w)).Nodup) (hu : w ~r u) (hv : dual w ~r v)
    (a : A) (eu : u.head? = some (Sum.inl a)) (ev : v.head? = some (Sum.inl a)) : False := by
  have h₁ := (in_marks a _).mpr (hu.mem_iff.mpr (List.mem_of_mem_head? eu))
  have h₂ := (in_marks a _).mpr (hv.mem_iff.mpr (List.mem_of_mem_head? ev))
  exact (List.nodup_append.mp h).2.2 _ h₁ _ h₂ rfl

lemma locate {w u v : List (Syll A)}
    (h : (marks w ++ marks (dual w)).Nodup) (hu : occurs w u) (hv : occurs w v)
    (a : A) (eu : u.head? = some (Sum.inl a)) (ev : v.head? = some (Sum.inl a)) :
    u = v := by
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact head_unique (List.nodup_append.mp h).1 hu hv a eu ev
  · exact (head_disjoint h hu hv a eu ev).elim
  · exact (head_disjoint h hv hu a ev eu).elim
  · exact head_unique (List.nodup_append.mp h).2.1 hu hv a eu ev

end FoxPolytopes
