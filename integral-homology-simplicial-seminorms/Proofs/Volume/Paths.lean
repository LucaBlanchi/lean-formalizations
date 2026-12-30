module
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Basic
public import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

abbrev F := FreeGroup Bool
def a : F := FreeGroup.of false
def b : F := FreeGroup.of true
def c : F := a*b*a⁻¹*b⁻¹
def fa := a*b*a
def fb := b*a

@[simp] lemma fixed_c : fa*fb*fa⁻¹*fb⁻¹ = c := by unfold fa fb c;group

/-- Two Nielsen twists fixing the boundary word. -/
def φ : MulAut F :=
  let p := FreeGroup.lift (fun i : Bool => if i then fb else fa)
  let r := FreeGroup.lift (fun i : Bool => if i then b*b*a⁻¹ else a*b⁻¹)
  have h : p.comp r = MonoidHom.id F := by
    ext i
    cases i <;> simp [p,r,fa,fb,a,b]; group
  have k : r.comp p = MonoidHom.id F := by
    ext i
    cases i <;> simp [p,r,fa,fb,a,b]; group
  { p with
    invFun := r
    left_inv := fun x => DFunLike.congr_fun k x
    right_inv := fun x => DFunLike.congr_fun h x }

@[simp] lemma φa : φ a = fa := FreeGroup.lift_apply_of
@[simp] lemma φb : φ b = fb := FreeGroup.lift_apply_of
@[simp] lemma φc : φ c = c := by rw [c,map_mul,map_mul,map_mul,map_inv,map_inv,φa,φb,fixed_c]; rfl

def stroll (u : F → F → ℝ) (s : F) : Equiv.Perm (F × ℝ) where
  toFun p := (p.1*s,p.2+u p.1 s)
  invFun p := (p.1*s⁻¹,p.2-u (p.1*s⁻¹) s)
  left_inv := by rintro ⟨x,v⟩;simp
  right_inv := by rintro ⟨x,v⟩;simp

def run (u : F → F → ℝ) := FreeGroup.lift (fun i => (stroll u (FreeGroup.of i))⁻¹)

def path (u : F → F → ℝ) (x : F) := (run u x⁻¹ (1,0)).2

lemma first (u : F → F → ℝ) (x : F) (z : F × ℝ) : (run u x⁻¹ z).1 = z.1*x := by
  induction x using FreeGroup.induction_on generalizing z with
  | one => simp
  | of i => simp [run,stroll]
  | inv_of i _ => simp [run,stroll]
  | mul x y hx hy =>
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply,hy,hx,mul_assoc]

@[simp] lemma path_one (u : F → F → ℝ) : path u 1 = 0 := by simp [path]

lemma path_letter (u : F → F → ℝ) (x : F) (i : Bool) :
    path u (x * FreeGroup.of i) = path u x + u x (FreeGroup.of i) := by
  unfold path
  rw [mul_inv_rev,map_mul,map_inv,Equiv.Perm.mul_apply,
    show run u (FreeGroup.of i) = _ from FreeGroup.lift_apply_of,inv_inv]
  change _ + u (run u x⁻¹ (1,0)).1 _ = _
  rw [first,one_mul]

end ZeroSeminorm.Vol
