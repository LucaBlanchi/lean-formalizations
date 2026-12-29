module

public import Proofs.WordModel
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

namespace ZeroSeminorm.Words

open Primrec FreeGroup

abbrev RawWord (α : Type) := List (α × Bool)
abbrev Factor (α : Type) := RawWord α × RawWord α × Bool

variable {α : Type} [DecidableEq α]

def cancel (u : (α × Bool) × RawWord α) : RawWord α :=
  List.casesOn u.2 [u.1] fun x l =>
    if u.1.1 = x.1 ∧ u.1.2 = !x.2 then l else u.1 :: x :: l

theorem cancel_pr [Primcodable α] : Primrec (@cancel α _) := by
  let L : (α × Bool) × RawWord α → ((α × Bool) × RawWord α) → RawWord α :=
    fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2
  have H : Primrec₂ L := by
    apply Primrec₂.mk
    exact Primrec.ite ((Primrec.eq.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd))).and
      (Primrec.eq.comp (snd.comp (fst.comp fst)) (Primrec.not.comp (snd.comp (fst.comp snd)))))
      (snd.comp snd) (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (snd.comp snd)))
  exact list_casesOn snd (list_cons.comp fst (const [])) H

theorem reduce_pr [Primcodable α] : Primrec (@FreeGroup.reduce α _) := by
  have H : Primrec₂ (fun (_ : RawWord α) (p : (α × Bool) × RawWord α) => cancel p) :=
    Primrec₂.mk (cancel_pr.comp snd)
  refine (list_foldr Primrec.id (const []) H).of_eq ?_
  intro w
  change w.foldr (fun b l => cancel (b,l)) [] = _
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldr_cons,ih];rfl

omit [DecidableEq α] in
theorem inverse_pr [Primcodable α] : Primrec (@FreeGroup.invRev α) := by
  have h : Primrec₂ (fun (_ : RawWord α) (x : α × Bool) => (x.1,!x.2)) :=
    Primrec₂.mk ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd)))
  exact list_reverse.comp (list_map Primrec.id h)

def conjWord (p : Factor α) : RawWord α :=
  let w := p.1 ++ p.2.1 ++ invRev p.1
  if p.2.2 = true then w else invRev w

omit [DecidableEq α] in
theorem conjugate_pr [Primcodable α] : Primrec (@conjWord α) := by
  have h : Primrec (fun p : Factor α => p.1 ++ p.2.1 ++ invRev p.1) :=
    list_append.comp (list_append.comp fst (fst.comp snd)) (inverse_pr.comp fst)
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) h (inverse_pr.comp h)

def formalProd (l : List (Factor α)) := l.flatMap conjWord

omit [DecidableEq α] in
theorem prod_pr [Primcodable α] : Primrec (@formalProd α) :=
  list_flatMap (g := fun (_ : List (Factor α)) p => conjWord p) Primrec.id
    (Primrec₂.mk (conjugate_pr.comp snd))

theorem normal_iff (S : Set (RawWord α)) (x : FreeGroup α) :
    x ∈ Subgroup.normalClosure (FreeGroup.mk '' S) ↔
      ∃ l : List (Factor α), (∀ p ∈ l, p.2.1 ∈ S) ∧ FreeGroup.mk (formalProd l) = x := by
  constructor
  · intro hx
    rw [Subgroup.normalClosure] at hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨[],by simp,rfl⟩
    | mul_left x hx y _ ih =>
      obtain ⟨l,h,rfl⟩ := ih
      obtain ⟨a,⟨w,hw,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g,rfl⟩ := isConj_iff.mp h
      refine ⟨(g.toWord,w,true)::l,List.forall_mem_cons.mpr ⟨hw,‹∀ p ∈ l, p.2.1 ∈ S›⟩,?_⟩
      simp only [formalProd,List.flatMap_cons,conjWord,ite_true,← mul_mk,← inv_mk,mk_toWord]
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨l,h,rfl⟩ := ih
      obtain ⟨a,⟨w,hw,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g,rfl⟩ := isConj_iff.mp h
      refine ⟨(g.toWord,w,false)::l,List.forall_mem_cons.mpr ⟨hw,‹∀ p ∈ l, p.2.1 ∈ S›⟩,?_⟩
      simp only [formalProd,List.flatMap_cons,conjWord,Bool.false_eq_true,ite_false,← mul_mk,
        ← inv_mk,mk_toWord]
  · rintro ⟨l,h,rfl⟩
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons p l ih =>
      obtain ⟨r,t⟩ := List.forall_mem_cons.mp h
      have hh : FreeGroup.mk p.1 * FreeGroup.mk p.2.1 * (FreeGroup.mk p.1)⁻¹ ∈
          Subgroup.normalClosure (FreeGroup.mk '' S) :=
        Subgroup.conjugatesOfSet_subset_normalClosure (Group.mem_conjugatesOfSet_iff.mpr
          ⟨_,⟨_,r,rfl⟩,isConj_iff.mpr ⟨_,rfl⟩⟩)
      rw [formalProd,List.flatMap_cons,← mul_mk]
      apply Subgroup.mul_mem _ _ (ih t)
      unfold conjWord
      dsimp only
      split <;> simp only [← mul_mk,← inv_mk]
      · exact hh
      · exact Subgroup.inv_mem _ hh

end ZeroSeminorm.Words
