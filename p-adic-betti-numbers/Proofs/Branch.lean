module

public import Proofs.Marker
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

@[expose] public noncomputable section

namespace PadicBetti.Power

open FreeGroup (of lift_apply_of)
variable {I A : Type}

abbrev Core (I A : Type) := (I × Fin 3) ⊕ A
abbrev Hub (I A : Type) := Base I (Core I A)
abbrev F := FreeGroup (Fin 4)

def V : F := comm (of 0) (of 1) * comm (of 2) (of 3)

def pr (i : I) (j : Fin 3) : Core I A := .inl (i,j)

variable (e : I → FreeGroup A)

def fourth (i : I) : FreeGroup (Core I A) :=
  FreeGroup.map Sum.inr (e i) * comm (of (pr i 1)) (of (pr i 2))

def suffix (i : I) : FreeGroup (Core I A) := comm (of (pr i 0)) (fourth e i)

def place (i : I) : Fin 4 → FreeGroup (Hub I A)
  | 0 => of (left i)
  | 1 => of (right i)
  | 2 => of (.inr (pr i 0))
  | 3 => FreeGroup.map Sum.inr (fourth e i)

def branch (i : I) := FreeGroup.lift (place e i)

lemma edge [DecidableEq (Core I A)] (i : I) :
    branch e i V = (prefixing (suffix e)).W i := by
  rw [prefixing_W]
  simp only [V,branch,comm,suffix,map_mul,map_inv,lift_apply_of,FreeGroup.map.of]
  rfl

/-- The extra commutator can carry a free letter on a single sheet of a
two-sheeted permutation action. -/
def flipSheet : Equiv.Perm (Bool × F) :=
  ⟨fun (b,x) => (!b,x),fun (b,x) => (!b,x),by simp [Function.LeftInverse],
    by simp [Function.RightInverse,Function.LeftInverse]⟩

def shift (z : F) : Equiv.Perm (Bool × F) :=
  ⟨fun (b,x) => (b,if b then z*x else x),fun (b,x) => (b,if b then z⁻¹*x else x),
    by rintro ⟨_|_,x⟩ <;> simp,by rintro ⟨_|_,x⟩ <;> simp⟩

def move (z : F) : Equiv.Perm (Bool × F) :=
  ⟨fun (b,x) => (b,z*x),fun (b,x) => (b,z⁻¹*x),
    by simp [Function.LeftInverse],by simp [Function.RightInverse,Function.LeftInverse]⟩

def project : Hub I A → Equiv.Perm (Bool × F)
  | .inl (_,true) => move (of 0)
  | .inl (_,false) => move (of 1)
  | .inr (.inl (_,0)) => move (of 2)
  | .inr (.inl (_,1)) => flipSheet
  | .inr (.inl (_,2)) => shift (of 3)
  | .inr (.inr _) => 1

lemma test_place (i : I) (j : Fin 4) (x : F) :
    FreeGroup.lift project (place e i j) (false,x) = (false,of j * x) := by
  have hh : (FreeGroup.lift (project (I:=I) (A:=A))).comp
      (FreeGroup.map (Sum.inr ∘ Sum.inr : A → Hub I A)) = 1 := by
    ext a : 1
    simp [project]
  have he := DFunLike.congr_fun hh (e i)
  simp only [MonoidHom.comp_apply,MonoidHom.one_apply] at he
  fin_cases j <;> simp only [place,fourth,comm,map_mul,map_inv,
    FreeGroup.map.comp,FreeGroup.map.of,FreeGroup.lift_apply_of,he,one_mul] <;> rfl

lemma branch_inj (i : I) : Function.Injective (branch e i) := by
  let f := (FreeGroup.lift project).comp (branch e i)
  have he (a : F) (x : F) : f a (false,x) = (false,a*x) := by
    induction a using FreeGroup.induction_on generalizing x with
    | one => simp
    | of j =>
      simp only [f,branch,MonoidHom.comp_apply,lift_apply_of]
      exact test_place e i j x
    | inv_of j hj =>
      rw [map_inv]
      apply (f (of j)).injective
      rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,hj,mul_inv_cancel_left]
    | mul a b ha hb => rw [map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]
  intro a b hab
  have h : f a = f b := congrArg (FreeGroup.lift project) hab
  have h' := he a 1
  rw [h,he] at h'
  simpa using h'.symm

end PadicBetti.Power
