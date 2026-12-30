module
public import Proofs.Test
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def alternating (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (V →ₗ[K] V →ₗ[K] K) where
  carrier := {A | ∀ v, A v v = 0}
  add_mem' := by intro A B h g v; simp [h v,g v]
  zero_mem' := by intro; simp
  smul_mem' := by intro c A h v; simp [h v]

abbrev Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] := ↥(alternating K V)
abbrev Net (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] := W →ₗ[K] Form K V

theorem alt (A : Form K V) (x : V) : A.val x x = 0 := A.property x

theorem skew (A : Form K V) (x y : V) : A.val y x = - A.val x y := by
  have h := alt A (x+y)
  simpa [map_add,alt,eq_neg_iff_add_eq_zero] using h

def radical (A : Form K V) := LinearMap.ker A.val

theorem rad_iff (A : Form K V) (x : V) : x ∈ radical A ↔ ∀ y, A.val x y = 0 :=
  ⟨fun h y => by rw [show A.val x = 0 from h]; rfl,fun h => LinearMap.ext h⟩

def iso (A B : Form K V) (T : V ≃ₗ[K] V) := ∀ x y, B.val (T x) (T y) = A.val x y

variable (b : Net K V W)

def bracket (x y : V) : Dual K W where
  toFun := fun l => (b l).val x y
  map_add' := by intros; simp
  map_smul' := by intros; simp

@[simp] theorem eval_bracket (x y : V) (l : W) : bracket b x y l = (b l).val x y := rfl
@[simp] theorem br_self (x : V) : bracket b x x = 0 := by ext; simp [alt]
@[simp] theorem br_add (x y z : V) : bracket b (x+y) z = bracket b x z + bracket b y z :=
  by ext; simp
@[simp] theorem br_add' (x y z : V) : bracket b x (y+z) = bracket b x y + bracket b x z :=
  by ext; simp

@[ext] structure Box (b : Net K V W) where
  x : V
  z : Dual K W


variable {b}
def coords (b : Net K V W) : Box b ≃ V × Dual K W where
  toFun g := (g.x,g.z)
  invFun v := ⟨v.1,v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite V] [Finite (Dual K W)] : Finite (Box b) := Finite.of_equiv _ (coords b).symm

instance : One (Box b) := ⟨⟨0,0⟩⟩
instance : Mul (Box b) := ⟨fun g h => ⟨g.x+h.x,g.z+h.z+bracket b g.x h.x⟩⟩
instance : Inv (Box b) := ⟨fun g => ⟨-g.x,-g.z⟩⟩

@[simp] theorem ox : (1 : Box b).x = 0 := rfl
@[simp] theorem oz : (1 : Box b).z = 0 := rfl
@[simp] theorem mx (g h : Box b) : (g*h).x = g.x+h.x := rfl
@[simp] theorem mz (g h : Box b) : (g*h).z = g.z+h.z+bracket b g.x h.x := rfl
@[simp] theorem ix (g : Box b) : g⁻¹.x = -g.x := rfl
@[simp] theorem iz (g : Box b) : g⁻¹.z = -g.z := rfl

instance : Group (Box b) where
  mul_assoc g h i := by ext <;> simp <;> abel
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp [alt]

end WordTests.Pencil
