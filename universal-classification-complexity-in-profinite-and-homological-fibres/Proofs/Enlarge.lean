module

public import Proofs.LateShift
public import Proofs.RetractBase

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]

abbrev Big (Y : Type) := (Y ⊕ Y) ⊕ Unit
abbrev J (Y K : Type) [Group K] := BaseK (Big Y) K
abbrev W (Y K : Type) [Group K] :=
  Coprod (FreeGroup Unit) (Coprod (FreeGroup (Big Y)) K)

def firstLetter (y : Y) : Big Y := .inl (.inl y)
def extra (y : Y) : Big Y := .inl (.inr y)
def anchor (Y : Type) : FreeGroup (Big Y) := FreeGroup.of (.inr ())
def aLetter (y : Y) := FreeGroup.of (firstLetter y)
def bLetter (y : Y) := FreeGroup.of (extra y)

def vertex (Y K : Type) [Group K] : FreeGroup (Big Y) →* J Y K :=
  Coprod.inl.comp Coprod.inl

def mover (Y K : Type) [Group K] : W Y K := Coprod.inl (FreeGroup.of ())

def split (X Z : Type) : FreeGroup (X ⊕ Z) ≃* Coprod (FreeGroup X) (FreeGroup Z) := by
  let f : FreeGroup (X ⊕ Z) →* Coprod (FreeGroup X) (FreeGroup Z) :=
    FreeGroup.lift (Sum.elim (Coprod.inl ∘ FreeGroup.of) (Coprod.inr ∘ FreeGroup.of))
  let g : Coprod (FreeGroup X) (FreeGroup Z) →* FreeGroup (X ⊕ Z) :=
    Coprod.lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr)
  refine MonoidHom.toMulEquiv f g ?_ ?_
  · apply FreeGroup.ext_hom; rintro (a|a) <;> simp [f,g,FreeGroup.map.of]
  apply Coprod.hom_ext <;> apply FreeGroup.ext_hom <;> intro i <;>
    simp [f,g,FreeGroup.map.of]

def regroup (Y K : Type) [Group K] : J Y K ≃* Coprod (FreeGroup (Y ⊕ Y)) (W Y K) :=
  (((MulEquiv.coprodAssoc _ _ _).trans
    ((split (Y ⊕ Y) Unit).coprodCongr (MulEquiv.refl _))).trans (MulEquiv.coprodAssoc _ _ _))

def arrange (Y K : Type) [Group K] : J Y K ≃* Regular (Y ⊕ Y) (W Y K) :=
  (regroup Y K).trans (regular_equiv _ _)

lemma arrange_a (y : Y) : arrange Y K (vertex Y K (aLetter y)) =
    SemidirectProduct.inl (FreeGroup.of (1,.inl y)) := by
  exact into_left _

lemma arrange_b (y : Y) : arrange Y K (vertex Y K (bLetter y)) =
    SemidirectProduct.inl (FreeGroup.of (1,.inr y)) := by
  exact into_left _

lemma arrange_anchor : arrange Y K (vertex Y K (anchor Y)) =
    SemidirectProduct.inr (mover Y K) := by
  exact into_right _

lemma arrange_right (x : FreeGroup (Big Y)) : arrange Y K (Coprod.inl (Coprod.inr x)) =
    SemidirectProduct.inr (Coprod.inr (Coprod.inl x)) := by
  exact into_right _

lemma arrange_k (x : K) : arrange Y K (Coprod.inr x) =
    SemidirectProduct.inr (Coprod.inr (Coprod.inr x)) := by
  exact into_right _

lemma mover_inj : Function.Injective (fun n : ℕ => mover Y K ^ n) := by
  let f : W Y K →* Multiplicative ℤ :=
    Coprod.lift (FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)) 1
  intro n m h
  have e := congrArg (fun x => (f x).toAdd) h
  simpa [f,mover] using e

end ProfiniteFibres.Tower
