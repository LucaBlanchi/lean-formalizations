module
public import Proofs.Layers
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Tactic.Group
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)

abbrev P := FreeGroup Bool
def X : P := of false
def Y : P := of true
def a : P := ⁅X,Y⁆
def test (w : P) := ⁅a, w * a * w⁻¹⁆
def dx : P →* Multiplicative ℤ := lift (fun b => Multiplicative.ofAdd (if b then 0 else 1))
def dy : P →* Multiplicative ℤ := lift (fun b => Multiplicative.ofAdd (if b then 1 else 0))
def i (w : P) := (dx w).toAdd
def j (w : P) := (dy w).toAdd

@[simp] theorem i_mul (v w : P) : i (v*w) = i v + i w := by unfold i; rw [map_mul]; rfl
@[simp] theorem j_mul (v w : P) : j (v*w) = j v + j w := by unfold j; rw [map_mul]; rfl
@[simp] theorem i_X : i X = 1 := by simp [i,X,dx]
@[simp] theorem j_X : j X = 0 := by simp [j,X,dy]
@[simp] theorem i_Y : i Y = 0 := by simp [i,Y,dx]
@[simp] theorem j_Y : j Y = 1 := by simp [j,Y,dy]
@[simp] theorem i_pow (w : P) (k : ℤ) : i (w^k) = k*i w := by
  unfold i; rw [map_zpow, toAdd_zpow]; simp
@[simp] theorem j_pow (w : P) (k : ℤ) : j (w^k) = k*j w := by
  unfold j; rw [map_zpow,toAdd_zpow]; simp

theorem test_mem (w : P) : test w ∈ derivedSeries P 2 := by
  have ha : a ∈ derivedSeries P 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top X) (Subgroup.mem_top Y)
  exact Subgroup.commutator_mem_commutator ha ((derivedSeries_normal P 1).conj_mem _ ha w)

def shear (k : ℤ) : P →* P := lift fun b => if b then Y else X * Y^k

@[simp] theorem shearX (k : ℤ) : shear k X = X * Y^k := by simp [shear,X]
@[simp] theorem shearY (k : ℤ) : shear k Y = Y := by simp [shear,Y]

theorem transform (k : ℤ) (w : P) :
    i (shear k w) = i w ∧ j (shear k w) = j w + i w*k := by
  induction w using FreeGroup.induction_on with
  | one => simp [i,j]
  | of b => cases b; change i (shear k X) = i X ∧ j (shear k X) = j X + i X*k; simp
            change i (shear k Y) = i Y ∧ j (shear k Y) = j Y + i Y*k; simp
  | inv_of b h =>
    rw [← zpow_neg_one (of b),map_zpow,i_pow,j_pow,i_pow,j_pow,h.1,h.2]
    constructor <;> ring
  | mul v w hv hw => simp [hv,hw]; ring

theorem shearTest (k : ℤ) (w : P) : shear k (test w) = test (shear k w) := by
  have e : shear k a = a := by
    rw [a,map_commutatorElement,shearX,shearY,commutatorElement_def,commutatorElement_def]
    group
  rw [test,map_commutatorElement,map_mul,map_mul,map_inv,e,test]

end FiniteResidual
