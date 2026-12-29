module
public import Proofs.Vec
public import Mathlib.Algebra.Module.ZMod
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]

variable {X : Type} [AddCommGroup X]
structure ErrorForm (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] where
  E : X → X → Z p
  zero : ∀ x, E x 0 = 0
  add : ∀ x y z, E x (y+z) = E x y + E x z
  sym : ∀ x y, E x y = E y x
  nil : ∀ x y, bar p (E x y) = 0

namespace ErrorForm
variable (F : ErrorForm p X)
@[ext] structure Twist (F : ErrorForm p X) where
  x : X
  z : Z p
instance : Add (Twist F) := ⟨fun u v => ⟨u.x+v.x,u.z+v.z+F.E u.x v.x⟩⟩
instance : Zero (Twist F) := ⟨⟨0,0⟩⟩
instance : Neg (Twist F) := ⟨fun u => ⟨-u.x,-u.z-F.E (-u.x) u.x⟩⟩
@[simp] theorem tx (u v : Twist F) : (u+v).x = u.x+v.x := rfl
@[simp] theorem tz (u v : Twist F) : (u+v).z = u.z+v.z+F.E u.x v.x := rfl
@[simp] theorem t0 : (0 : Twist F).x = 0 := rfl
@[simp] theorem t1 : (0 : Twist F).z = 0 := rfl
@[simp] theorem tn (u : Twist F) : (-u).x = -u.x := rfl
@[simp] theorem tm (u : Twist F) : (-u).z = -u.z - F.E (-u.x) u.x := rfl
theorem zero' (x : X) : F.E 0 x = 0 := (F.sym _ _).trans (F.zero x)
theorem add' (x y z : X) : F.E (x+y) z = F.E x z + F.E y z := by
  rw [F.sym,F.add,F.sym z x,F.sym z y]
instance : AddCommGroup (Twist F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext1 <;> simp [F.add,F.add'] <;> abel
  zero_add a := by ext1 <;> simp [F.zero']
  add_zero a := by ext1 <;> simp [F.zero]
  neg_add_cancel a := by ext1 <;> simp; abel
  add_comm a b := by ext1 <;> simp [F.sym a.x b.x] <;> abel

def proj : Twist F →+ X := ⟨⟨Twist.x,rfl⟩,fun _ _ => rfl⟩
def cen : Z p →+ Twist F :=
  ⟨⟨fun z => ⟨0,z⟩,rfl⟩,fun _ _ => by ext1 <;> simp [F.zero]⟩
def reduce : Twist F →+ (ZMod p × ZMod p) :=
  ⟨⟨fun u => bar p u.z,map_zero _⟩,fun _ _ => by simp [F.nil]⟩

theorem refinement [Module (ZMod p) X] :
    ∃ t : X → Z p, t 0 = 0 ∧ ∀ x y, t (x+y) = t x + t y + F.E x y := by
  let U := (nsmulAddMonoidHom (α := Twist F) p).ker
  let _ : Module (ZMod p) U := AddCommGroup.zmodModule (n := p)
    (fun u => Subtype.ext (show p • u.val = 0 from u.property))
  let π := (F.proj.comp U.subtype).toZModLinearMap p
  have H : Function.Surjective π := by
    intro x
    let a : Twist F := ⟨x,0⟩
    have hx : (p • a).x = 0 := by
      change F.proj (p • a) = 0
      rw [map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),CharP.cast_eq_zero,zero_smul]
    have hz : bar p (p • a).z = 0 := by
      change F.reduce (p • a) = 0
      rw [map_nsmul, show F.reduce a = 0 from map_zero (bar p),smul_zero]
    obtain ⟨z,hz'⟩ := ker_bar' hz
    have ha : p • a = F.cen (p • z) := Twist.ext hx hz'
    refine ⟨⟨a-F.cen z,show p • (a - F.cen z) = 0 by
      rw [smul_sub,ha,map_nsmul,sub_self]⟩,?_⟩
    change F.proj (a-F.cen z) = x
    rw [map_sub,show F.proj (F.cen z) = 0 from rfl,sub_zero]; rfl
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr H)
  have e (x : X) : (g x).val.x = x := DFunLike.congr_fun hg x
  refine ⟨fun x => (g x).val.z,by dsimp only; rw [map_zero]; rfl,fun x y => ?_⟩
  dsimp only; rw [map_add]
  change (g x).val.z+(g y).val.z+F.E (g x).val.x (g y).val.x = _
  rw [e,e]

