module
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace Alexander
open Finset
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

def test (r : A →+ A) (X : Matrix I I ℤ) := Nat.card {x : I → A // ∀ i, r (x i) = dot (X i) x}

end Alexander
