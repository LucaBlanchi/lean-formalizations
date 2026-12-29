module
public import Proofs.Hierarchy.Extend
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra


@[ext] structure Box (a : K) where
  x : K
  z : K
  s : F

variable {a b : K}
def boxEquiv (a : K) : Box a ≃ K × K × F where
  toFun p := (p.x,p.z,p.s)
  invFun v := ⟨v.1,v.2.1,v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Box a) := Fintype.ofEquiv _ (boxEquiv a).symm

instance : One (Box a) := ⟨⟨0,0,0⟩⟩
instance : Mul (Box a) := ⟨fun p q =>
  ⟨p.x + q.x,p.z + q.z + pair p.x q.x + p.s • (a * q.x),p.s+q.s⟩⟩
instance : Inv (Box a) := ⟨fun p => ⟨p.x,p.z+p.x+p.s • (a*p.x),p.s⟩⟩

@[simp] theorem mx (p q : Box a) : (p*q).x = p.x + q.x := rfl
@[simp] theorem mz (p q : Box a) :
    (p*q).z = p.z + q.z + pair p.x q.x + p.s • (a*q.x) := rfl
@[simp] theorem ms (p q : Box a) : (p*q).s = p.s + q.s := rfl
omit [Fintype K] [CharP K 2] in @[simp] theorem ox : (1 : Box a).x = 0 := rfl
omit [Fintype K] [CharP K 2] in @[simp] theorem oz : (1 : Box a).z = 0 := rfl
omit [Fintype K] [CharP K 2] in @[simp] theorem os : (1 : Box a).s = 0 := rfl

instance : Group (Box a) where
  mul_assoc p q r := by ext <;> simp [mul_add,add_smul,smul_add] <;> abel
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    change (⟨p.x,p.z+p.x+p.s • (a*p.x),p.s⟩ : Box a) * p = 1
    ext <;> simp [CharTwo.add_self_eq_zero]
    rw [show ∀ x y z : K, x+y+z+x+y+z = (x+y+z)+(x+y+z) by intros; abel,
      CharTwo.add_self_eq_zero]

theorem bit (s : F) : s = 0 ∨ s = 1 := by revert s; decide

def centre (a z : K) : Box a := ⟨0,z,0⟩
def point (a x : K) : Box a := ⟨x,0,0⟩
def out (a u : K) : Box a := ⟨u,0,1⟩
def coord (a u d z : K) (s : F) : Box a :=
  ⟨d + s • u,z + s • pair d u,s⟩

theorem square (g : Box a) : g*g = centre a (g.x + g.s • (a*g.x)) := by
  ext <;> simp [centre,CharTwo.add_self_eq_zero]

theorem coord_mul (a u d z e w : K) (s t : F) :
    coord a u d z s * coord a u e w t =
    coord a u (d+e) (z+w+pair d e+s • (a*e)+(s*t) • ((1+a)*u)) (s+t) := by
  rcases bit s with rfl|rfl <;> rcases bit t with rfl|rfl <;>
    ext <;> simp [coord,CharTwo.add_self_eq_zero,add_mul,mul_add,pair_com u e] <;> grind

def chart (a u : K) : (K × K × F) ≃ Box a where
  toFun v := coord a u v.1 v.2.1 v.2.2
  invFun p := (p.x-p.s • u,p.z-p.s • pair (p.x-p.s • u) u,p.s)
  left_inv v := by simp [coord]
  right_inv p := by simp [coord]
end TwoProfiles
