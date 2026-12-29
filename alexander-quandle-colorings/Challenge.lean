module
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
namespace Alexander
open Function Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

def dual (r : A →+ A) : AddChar A ℂ →+ AddChar A ℂ where
  toFun χ := χ.compAddMonoidHom (AddMonoidHom.id A - r)
  map_zero' := rfl
  map_add' _ _ := rfl

def doubleR (r : A →+ A) := r.prodMap (dual r)

def dot (u : I → ℤ) (x : I → A) := ∑ i, u i • x i

def mat (r : A →+ A) (V : Matrix I I ℤ) : (I → A) →+ (I → A) where
  toFun x i := dot (V i) x - r (dot ((V - V.transpose) i) x)
  map_zero' := by ext; simp [dot]
  map_add' x y := by
    ext; simp [dot, smul_add, sum_add_distrib]; abel

def colors (r : A →+ A) (V : Matrix I I ℤ) :=
  Nat.card A * Nat.card {x // mat r V x = 0}

def equivalent (r : A →+ A) (s : B →+ B) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Matrix J J ℤ),
    (V - V.transpose).det = 1 → colors r V = colors s V

def same (r : A →+ A) (s : B →+ B) :=
  ∃ e : A ≃+ B, ∀ x, e (r x) = s (e x)

def mirror (r : A →+ A) := AddMonoidHom.id A - r

open Matrix in
variable [DecidableEq I] in
def special (X : Matrix I I ℤ) := fromBlocks 0 X (X.transpose - 1) 0

def X₃ : Matrix (Fin 3) (Fin 3) ℤ := !![2,1,0;0,2,3;0,0,2]

abbrev H := ZMod 27 × ZMod 3

def shift (b : ZMod 3) : ZMod 27 := 9 * b.val

def R : H →+ H where
  toFun x := (2*x.1 + shift x.2, 2*x.2)
  map_zero' := by simp [shift]
  map_add' x y := by
    have e : ∀ a b, shift (a+b) = shift a + shift b := by decide
    simp [e]; constructor <;> ring

variable (r : A →+ A) (s : B →+ B) [Fintype A] [Fintype B]

theorem criterion (hr : Bijective r) (hu : Bijective (mirror r))
    (hs : Bijective s) (hv : Bijective (mirror s)) :
    equivalent r s ↔ same (doubleR r) (doubleR s) := by
  sorry

theorem example81 :
    Nat.card H = 81 ∧ Function.Bijective R ∧ Function.Bijective (mirror R) ∧
    (special X₃ - (special X₃).transpose).det = 1 ∧
    colors R (special X₃) = 3^14 ∧ colors (mirror R) (special X₃) = 3^15 ∧
    ¬ equivalent R (mirror R) := by
  sorry

end Alexander
