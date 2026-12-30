module

public import Proofs.DensePair

@[expose] public noncomputable section
namespace PadicBetti.Single.Double
open Power
open FreeGroup (of)
variable {A H : Type} [Group H]

abbrev Half (A : Type) := Base Unit A
abbrev Alphabet (A : Type) := Half A ⊕ Half A

def copy (b : Bool) : FreeGroup (Half A) →* FreeGroup (Alphabet A) :=
  FreeGroup.map (if b then Sum.inl else Sum.inr)

variable (w : FreeGroup A)

def edge : FreeGroup (Half A) :=
  comm (of (left ())) (of (right ())) * FreeGroup.map Sum.inr w

def rel := copy true (edge w) * (copy false (edge w))⁻¹
abbrev Source := PresentedGroup {rel w}

def row (b : Bool) : FreeGroup (Half A) →* Source w :=
  (PresentedGroup.mk _).comp (copy b)

def star [DecidableEq A] : Star Unit (Half A) (FreeGroup (Half A)) (Source w) where
  P := prefixing (fun _ => w)
  V := edge w
  branch _ := MonoidHom.id _
  mono _ := Function.injective_id
  edge _ := (prefixing_W (fun _ => w) ()).symm
  hub := row w true
  leaf _ := row w false
  common _ := by
    rw [prefixing_W]
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (show rel w ∈ ({rel w} : Set _) from rfl)).symm

lemma generated [DecidableEq A] : (star w).generated := by
  apply top_unique
  rw [← PresentedGroup.closure_range_of]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,rfl⟩
  apply Subgroup.subset_closure
  rcases a with h|j
  · exact Or.inl ⟨of h,rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨(),of j,rfl⟩)

def label (f g : FreeGroup (Half A) →* H) : Alphabet A → H :=
  Sum.elim (fun a => f (of a)) (fun a => g (of a))

lemma eval (a : Alphabet A → H) (b : Bool) (x : FreeGroup (Half A)) :
    FreeGroup.lift a (copy b x) =
    FreeGroup.lift (fun y => a (if b then .inl y else .inr y)) x := by
  have hh : (FreeGroup.lift a).comp (copy b) =
      FreeGroup.lift (fun y => a (if b then .inl y else .inr y)) := by
    ext y : 1; cases b <;> simp [copy]
  exact DFunLike.congr_fun hh _

def glue (f g : FreeGroup (Half A) →* H) (h : f (edge w) = g (edge w)) :
    Source w →* H :=
  PresentedGroup.toGroup (f:=label f g) (by
    rintro _ (rfl : _ = rel w)
    have hh (t : FreeGroup (Half A) →* H) : FreeGroup.lift (fun a => t (of a)) = t := by
      ext a : 1; simp
    rw [rel,map_mul,map_inv,eval,eval]
    change FreeGroup.lift (fun a => f (of a)) _ * (FreeGroup.lift (fun a => g (of a)) _)⁻¹ = 1
    rw [hh,hh,h,mul_inv_cancel])

lemma glue_row (f g : FreeGroup (Half A) →* H) (h : f (edge w) = g (edge w)) (b : Bool) :
    (glue w f g h).comp (row w b) = if b then f else g := by
  ext a : 1
  cases b
  · change glue w f g h (PresentedGroup.of (.inr a)) = g (of a)
    rw [glue,PresentedGroup.toGroup.of]; rfl
  change glue w f g h (PresentedGroup.of (.inl a)) = f (of a)
  rw [glue,PresentedGroup.toGroup.of]; rfl

def rotate (n : ℕ) := (MulAut.conj ((edge w)^n)).toMonoidHom
lemma rotate_eq (n : ℕ) : MonoidHom.id _ (edge w) = rotate w n (edge w) := by
  change edge w = (edge w)^n * _ * ((edge w)^n)⁻¹
  rw [← pow_succ,pow_succ',mul_inv_cancel_right]
def twist (n : ℕ) : Source w →* FreeGroup (Half A) :=
  glue w (MonoidHom.id _) (rotate w n) (rotate_eq w n)

lemma fixes [DecidableEq A] (n : ℕ) (a : FreeGroup (Half A)) :
    twist w n ((star w).hub a) = a :=
  DFunLike.congr_fun (glue_row w _ _ (rotate_eq w n) true) a

lemma turns [DecidableEq A] (n : ℕ) (i : Unit) (a : FreeGroup (Half A)) :
    twist w n ((star w).leaf i a) =
      (star w).P.W i ^ n * ((star w).branch i a * ((star w).P.W i ^ n)⁻¹) := by
  rw [← (star w).edge]
  exact (DFunLike.congr_fun (glue_row w (MonoidHom.id _) (rotate w n) (rotate_eq w n) false) a).trans
    (mul_assoc ((edge w)^n) a _)

end PadicBetti.Single.Double
