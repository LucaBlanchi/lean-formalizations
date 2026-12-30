module
public import Proofs.Shift.Ping

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def up (k : ℤ) : Plane ≃+ Plane where
  toFun x := (x.1 + k*x.2,x.2)
  invFun x := (x.1 - k*x.2,x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' x y := by ext <;> simp; ring

def low (k : ℤ) : Plane ≃+ Plane where
  toFun x := (x.1,x.2 + k*x.1)
  invFun x := (x.1,x.2 - k*x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' x y := by ext <;> simp; ring

abbrev Aut := Multiplicative (AddAut Plane)
def play : P →* Aut := lift fun b => Multiplicative.ofAdd (if b then low 3 else up 3)
def act (x : P) : Plane ≃+ Plane := (play x).toAdd
lemma act_mul (x y : P) (v : Plane) : act (x*y) v = act x (act y v) := by
  rw [act,map_mul];rfl
lemma act_one (v : Plane) : act 1 v = v := by rw [act,map_one];rfl
lemma act_back (x : P) (v : Plane) : act x⁻¹ (act x v) = v := by rw [← act_mul,inv_mul_cancel,act_one]
lemma act_of (b : Bool) : act (of b) = if b then low 3 else up 3 := by
  rw [act,play,lift_apply_of];rfl
lemma act_inv (b : Bool) : act (of b)⁻¹ = (if b then low 3 else up 3).symm := by
  rw [act,map_inv,play,lift_apply_of];rfl

abbrev base : Plane := (1,1)
def eye (g : Aut) (b : Bool) : ℤ := if b then (g.toAdd base).2 else (g.toAdd base).1

lemma move (b s : Bool) (g : Aut) : eye (play (Ping.letter b s)*g) b =
    eye g b + 3*Ping.signed s (eye g (!b)) := by
  cases b <;> cases s <;> simp only [Ping.letter,Bool.false_eq_true,↓reduceIte,play,lift_apply_of,map_inv]
  all_goals
    simp [eye,Ping.signed,up,low,sub_eq_add_neg]

lemma stay (b s : Bool) (g : Aut) : eye (play (Ping.letter b s)*g) (!b) = eye g (!b) := by
  cases b <;> cases s <;> simp only [Ping.letter,Bool.false_eq_true,↓reduceIte,play,lift_apply_of,map_inv] <;> rfl

lemma fixes (x : P) (h : act x base = base) : x = 1 := by
  have hw : FreeGroup.IsReduced x.toWord := FreeGroup.isReduced_toWord
  have eq : FreeGroup.mk x.toWord = x := FreeGroup.mk_toWord
  cases he : x.toWord with
  | nil => rw [he] at eq; exact eq.symm
  | cons a l =>
    obtain ⟨b,s⟩ := a
    rw [he] at hw eq
    have H := Ping.cone_word play eye (le_refl 3) (by intro i;cases i <;> rfl) move stay l hw
    have hh (i : Bool) : eye (play x) i = 1 := by
      change (if i then (act x base).2 else (act x base).1) = _
      rw [h];cases i <;> rfl
    rw [eq,hh,hh] at H
    exact (Ping.unbalanced _ H).elim

lemma orbit_inj : Injective (fun w : P => act w base) := by
  intro x y he
  apply inv_mul_eq_one.mp
  apply fixes
  rw [act_mul,← show act x base = act y base from he,act_back]

end FiniteResidual.Shift
