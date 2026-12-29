module

public import Proofs.FoxRank

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers
variable {X T Q K : Type} [Group Q] [Field K]
variable (S : Set (Expr X T)) (ρ : T → Q)

abbrev Row := S × T
abbrev Centre := Hub (Row S) (X ⊕ T)
abbrev Alphabet := Gen (Row S) (X ⊕ T)

def word (i : Row S) := i.1.val.word
abbrev Source := Γ (word S)

def load : Centre S → Q
  | .inl _ => 1
  | .inr (.inl (i,j)) => if j=0 then ρ i.2 else 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr t)) => ρ t

def tag : Alphabet S → Q := Sum.elim (load S ρ) (fun _ => 1)
def old (x : X ⊕ T) : Alphabet S := .inl (.inr (.inr x))

def take (f : Alphabet S → Q → K) (x : X) := f (old S (.inl x))

def heads (i : Row S) (j : Fin 4) := hIn (place (word S) i j)

lemma h₃ (i : Row S) :
    heads S i 3 = FreeGroup.map (old S) (word S i) *
      comm (FreeGroup.of (.inl (.inr (pr i 1)))) (FreeGroup.of (.inl (.inr (pr i 2)))) := by
  simp only [heads,hIn,place,fourth,comm,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.comp]; rfl

lemma tag_branch (i : Row S) : FreeGroup.lift (load S ρ) (branch (word S) i V) = 1 := by
  let G := FreeGroup.lift (load S ρ)
  have he : G.comp (FreeGroup.map (Sum.inr ∘ Sum.inr)) =
      FreeGroup.lift (Sum.elim (fun _ : X => (1:Q)) ρ) := by
    ext x : 1
    cases x <;> simp [G,load]
  have hw : G (FreeGroup.map (Sum.inr ∘ Sum.inr) (word S i)) = 1 := by
    rw [← MonoidHom.comp_apply,he,word,Expr.killed]
  simp only [G] at hw
  simp only [V,branch,comm,map_mul,map_inv,FreeGroup.lift_apply_of,place,fourth,
    FreeGroup.map.comp,FreeGroup.map.of,hw]
  simp [load,left,right,pr]

def toFirst : Source S →* Q :=
  glue (word S) (FreeGroup.lift (load S ρ)) (fun _ => 1) (tag_branch S ρ)

lemma toFirst_eq : marking (rel (word S)) (toFirst S ρ) = tag S ρ := by
  funext a
  rcases a with h|⟨i,j⟩
  · change toFirst S ρ (hub (word S) (FreeGroup.of h)) = load S ρ h
    rw [toFirst,glue_h,FreeGroup.lift_apply_of]
  · change toFirst S ρ (leaf (word S) i (FreeGroup.of j)) = 1
    rw [toFirst,glue_l]; rfl

lemma toFirst_leaf (i : Row S) (x : F) : toFirst S ρ (leaf (word S) i x) = 1 := by
  rw [toFirst,glue_l]; rfl

lemma mapped {G : Type} [Group G] (π : Q →* G) :
    π.comp (toFirst S ρ) = toFirst S (π ∘ ρ) := by
  apply PresentedGroup.ext
  intro x
  change π (marking _ (toFirst S ρ) x) = marking _ (toFirst S (π ∘ ρ)) x
  rw [toFirst_eq,toFirst_eq]
  rcases x with (a|⟨i,j⟩|(_|_))|l <;> simp [tag,load,apply_ite π]

lemma onto_first (hs : Function.Surjective (FreeGroup.lift ρ)) :
    Function.Surjective (toFirst S ρ) := by
  have he : (toFirst S ρ).comp (FreeGroup.lift
      (fun t => PresentedGroup.of (rels:=rels (word S)) (old S (.inr t)))) = FreeGroup.lift ρ := by
    ext t : 1
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    change marking _ (toFirst S ρ) _ = _
    rw [toFirst_eq]; rfl
  rw [← he] at hs
  exact Function.Surjective.of_comp hs

lemma comm_kill (a b : Lift K Q) (ha : a.base = 1) (hb : b.base = 1) : comm a b = 1 := by
  rw [comm,Lift.up_commute _ _ ha hb,mul_inv_cancel_right,mul_inv_cancel]

lemma fourth_eval (i : Row S) (f : Alphabet S → Q → K) :
    evaluate (tag S ρ) f (heads S i 3) =
      Lift.up (Expr.eval (Expr.trans K ρ) (take S f) i.1.val) := by
  rw [h₃,map_mul,comm,map_mul,map_mul,map_mul,map_inv,map_inv,evaluate_of,evaluate_of]
  have h : comm (evaluate (tag S ρ) f (FreeGroup.of (.inl (.inr (pr i 1)))))
      (evaluate (tag S ρ) f (FreeGroup.of (.inl (.inr (pr i 2))))) = 1 :=
    comm_kill _ _ (by rw [evaluate_of]; rfl) (by rw [evaluate_of]; rfl)
  rw [evaluate_of,evaluate_of,comm] at h
  rw [h,mul_one,← MonoidHom.comp_apply,word]
  apply Expr.linearize
  · intro x
    rw [MonoidHom.comp_apply,FreeGroup.map.of,evaluate_of]; rfl
  · intro t
    rw [MonoidHom.comp_apply,FreeGroup.map.of,evaluate_of]; rfl

end PadicBetti.Power
