module

public import Proofs.Shapiro
public import Mathlib.Algebra.Group.MinimalAxioms

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical

variable {K Γ Q : Type} [Field K] [Group Γ] [Group Q]

/-- The extension encoding the cocycle identity for right translation. -/
@[ext] structure Lift (K Q : Type) where
  base : Q
  fibre : Q → K

namespace Lift

instance : One (Lift K Q) := ⟨⟨1,0⟩⟩
instance : Mul (Lift K Q) := ⟨fun a b =>
  ⟨a.base * b.base, fun q => a.fibre q + b.fibre (q * a.base)⟩⟩
instance : Inv (Lift K Q) := ⟨fun a =>
  ⟨a.base⁻¹, fun q => - a.fibre (q * a.base⁻¹)⟩⟩

@[simp] theorem base_one : (1 : Lift K Q).base = 1 := rfl
@[simp] theorem fibre_one (q : Q) : (1 : Lift K Q).fibre q = 0 := rfl
@[simp] theorem base_mul (a b : Lift K Q) : (a*b).base = a.base * b.base := rfl
@[simp] theorem fibre_mul (a b : Lift K Q) (q : Q) :
    (a*b).fibre q = a.fibre q + b.fibre (q*a.base) := rfl
@[simp] theorem base_inv (a : Lift K Q) : (a⁻¹).base = a.base⁻¹ := rfl
@[simp] theorem fibre_inv (a : Lift K Q) (q : Q) :
    (a⁻¹).fibre q = -(a.fibre (q*a.base⁻¹)) := rfl

instance : Group (Lift K Q) :=
  Group.ofRightAxioms
    (by intro a b c; ext <;> simp [mul_assoc,add_assoc])
    (by intro a; ext <;> simp)
    (by intro a; ext <;> simp)

def down (K Q : Type) [Field K] [Group Q] : Lift K Q →* Q where
  toFun := base
  map_mul' _ _ := rfl
  map_one' := rfl

def up (f : Q → K) : Lift K Q := ⟨1,f⟩

theorem up_iff (f : Q → K) : up f = 1 ↔ f = 0 :=
  ⟨fun h => congrArg fibre h,by rintro rfl; rfl⟩

theorem up_sub (f g : Q → K) : up f * (up g)⁻¹ = up (f-g) := by
  ext <;> simp [up,sub_eq_add_neg]

theorem up_shift (a : Lift K Q) (f : Q → K) :
    a * up f * a⁻¹ = up (fun q => f (q*a.base)) := by
  ext <;> simp [up]

theorem up_commute (a b : Lift K Q) (ha : a.base = 1) (hb : b.base = 1) :
    a*b = b*a := by
  ext <;> simp [ha,hb,add_comm]

def ofCrossed {ρ : Γ →* Q} (d : crossed K ρ) : Γ →* Lift K Q where
  toFun x := ⟨ρ x,d.val x⟩
  map_mul' x y := by
    ext
    · exact map_mul ρ x y
    · exact crossed_identity d x y _
  map_one' := by
    ext
    · exact map_one ρ
    · rename_i q
      simpa using (crossed_identity d 1 1 q).symm

def asCrossed {ρ : Γ →* Q} (F : Γ →* Lift K Q)
    (e : (down K Q).comp F = ρ) : crossed K ρ :=
  ⟨fun x => (F x).fibre,by
    intro x y q
    have h : (F x).base = ρ x := DFunLike.congr_fun e x
    simp [h]⟩

end Lift

variable {X T : Type}

/-- Matrix expressions with integer coefficients, written using subtraction
and translates. The word associated with an expression linearizes it. -/
inductive Expr (X T : Type)
  | atom (x : X)
  | zero
  | sub (a b : Expr X T)
  | shift (t : T) (a : Expr X T)

namespace Expr

variable {V : Type} [AddCommGroup V] [Module K V]

def eval (A : T → Module.End K V) (f : X → V) : Expr X T → V
  | .atom x => f x
  | .zero => 0
  | .sub a b => eval A f a - eval A f b
  | .shift t a => A t (eval A f a)

def word : Expr X T → FreeGroup (X ⊕ T)
  | .atom x => FreeGroup.of (.inl x)
  | .zero => 1
  | .sub a b => word a * (word b)⁻¹
  | .shift t a => FreeGroup.of (.inr t) * word a * (FreeGroup.of (.inr t))⁻¹

def trans (K : Type) [Field K] (ρ : T → Q) (t : T) : Module.End K (Q → K) where
  toFun f q := f (q*ρ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linearize (e : Expr X T) (F : FreeGroup (X ⊕ T) →* Lift K Q)
    (f : X → Q → K) (ρ : T → Q)
    (hx : ∀ x, F (FreeGroup.of (.inl x)) = Lift.up (f x))
    (ht : ∀ t, (F (FreeGroup.of (.inr t))).base = ρ t) :
    F e.word = Lift.up (eval (trans K ρ) f e) := by
  induction e with
  | atom x => exact hx x
  | zero => exact map_one F
  | sub a b ha hb => rw [word,map_mul,map_inv,ha,hb,Lift.up_sub,eval]
  | shift t a ha =>
    rw [word,map_mul,map_mul,map_inv,ha,Lift.up_shift,ht]
    rfl

theorem killed (e : Expr X T) (ρ : T → Q) :
    FreeGroup.lift (Sum.elim (fun _ : X => (1:Q)) ρ) e.word = 1 := by
  induction e <;> simp_all [word]

variable (S : Set (Expr X T)) (A : T → Module.End K V)

theorem eval_zero (e : Expr X T) : eval A 0 e = 0 := by
  induction e <;> simp_all [eval]

theorem eval_add (f g : X → V) (e : Expr X T) : eval A (f+g) e = eval A f e + eval A g e := by
  induction e <;> simp_all [eval]
  abel

theorem eval_smul (c : K) (f : X → V) (e : Expr X T) : eval A (c • f) e = c • eval A f e := by
  induction e <;> simp_all [eval,smul_sub]

def sol : Submodule K (X → V) where
  carrier := {f | ∀ e ∈ S, eval A f e = 0}
  zero_mem' := by intro e _; exact eval_zero A e
  add_mem' := by
    intro f g hf hg e he
    rw [eval_add,hf e he,hg e he,add_zero]
  smul_mem' := by
    intro c f hf e he
    rw [eval_smul,hf e he,smul_zero]

end Expr

end PadicBetti.Covers
