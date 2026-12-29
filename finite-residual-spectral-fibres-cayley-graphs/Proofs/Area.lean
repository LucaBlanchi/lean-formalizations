module
public import Proofs.FreeLayers
public import Proofs.Separate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
namespace Area
variable {V R : Type} [AddCommGroup V] [Fintype V] [CommRing R]

def cross (z : V) (a b : V → R) := ∑ t, a t * b (t-z)

theorem translate (z w : V) (a b : V → R) :
    (∑ t, a (t-z) * b (t-z-w)) = cross w a b :=
  Fintype.sum_equiv (Equiv.subRight z) _ _ (by intro; rfl)

@[ext] structure W (V R : Type) where
  z : V
  A : V → R
  B : V → R
  C : R

instance [Finite R] : Finite (W V R) := Finite.of_injective
  (fun w : W V R => (w.z,w.A,w.B,w.C)) (by intro a b h; simp at h; exact W.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

def unit : W V R := ⟨0,0,0,0⟩
def times (v w : W V R) : W V R := ⟨v.z+w.z,fun t => v.A t + w.A (t - v.z),
    fun t => v.B t + w.B (t - v.z),v.C + w.C + cross v.z v.A w.B⟩
def inverse (v : W V R) : W V R := ⟨-v.z,fun t => -v.A (t + v.z),fun t => -v.B (t+v.z),
     cross 0 v.A v.B - v.C⟩

instance : Group (W V R) where
  one := unit
  mul := times
  inv := inverse
  mul_assoc := by
    intro a b c
    change times (times a b) c = times a (times b c)
    apply W.ext <;> simp [times,add_assoc,sub_add_eq_sub_sub]
    simp only [cross,sub_add_eq_sub_sub,add_mul,mul_add,sum_add_distrib]
    rw [translate]; unfold cross;ring
  one_mul := by intro a; change times unit a = a; apply W.ext <;> simp [times,unit,cross]
  mul_one := by intro a; change times a unit = a; apply W.ext <;> simp [times,unit,cross]
  inv_mul_cancel := by
    intro a; change times (inverse a) a = unit; apply W.ext <;> simp [times,inverse,unit]
    all_goals try (funext; simp)
    have h := translate (-a.z) 0 a.A a.B
    simp [cross] at h ⊢
    rw [h];ring

@[simp] theorem offset (g h : W V R) : (g*h).z = g.z+h.z := rfl
@[simp] theorem offset_inv (g : W V R) : g⁻¹.z = -g.z := rfl
@[simp] theorem offset_one : (1 : W V R).z = 0 := rfl
@[simp] theorem row (g h : W V R) (t : V) : (g*h).A t = g.A t+h.A (t-g.z) := rfl
@[simp] theorem col (g h : W V R) (t : V) : (g*h).B t = g.B t+h.B (t-g.z) := rfl
@[simp] theorem row_inv (g : W V R) (t : V) : g⁻¹.A t = -g.A (t+g.z) := rfl
@[simp] theorem col_inv (g : W V R) (t : V) : g⁻¹.B t = -g.B (t+g.z) := rfl
theorem center (g h : W V R) : (g*h).C = g.C + h.C + cross g.z g.A h.B := rfl

end Area
end FiniteResidual
