module
public import Proofs.Torus.Basis

@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

def target (a b r s : ℤ) (z : Six) : Six :=
  ![z 5, z 1, z 2, z 2-a*z 0+s*z 4, z 1+z 2+b*z 0+r*z 4, z 3]

def unTarget (a b r s : ℤ) (y : Six) : Six :=
  ![r*(y 2-y 3)+s*(y 4-y 1-y 2),y 1,y 2,y 5,
    a*(y 4-y 1-y 2)-b*(y 2-y 3),y 0]

def codomain {a b r s : ℤ} (h : r*a+s*b=1) : Six ≃ₗ[ℤ] Six where
  toFun := target a b r s
  invFun := unTarget a b r s
  left_inv z := by
    funext i
    fin_cases i <;> simp [target,unTarget] <;> first
      | linear_combination z 0*h
      | linear_combination z 4*h
  right_inv y := by
    funext i
    fin_cases i <;> simp [target,unTarget] <;> first
      | linear_combination (y 3-y 2)*h
      | linear_combination (y 4-y 1-y 2)*h
  map_add' x y := by
    funext i
    fin_cases i <;> simp [target] <;> ring
  map_smul' t x := by
    funext i
    fin_cases i <;> simp [target] <;> ring

def shear (u v : ℤ) (x : Six) : Six :=
  ![x 0,(v-u)*x 0+x 2,u*x 0+x 1+x 2,
    (u^2+u*v-v^2)*x 0+(u-v)*x 1+(2*u-v)*x 2+x 3,x 4,x 5]

def unShear (u v : ℤ) (y : Six) : Six :=
  let p := y 2-y 1-(2*u-v)*y 0
  let q := y 1-(v-u)*y 0
  ![y 0,p,q,y 3-(u^2+u*v-v^2)*y 0-(u-v)*p-(2*u-v)*q,y 4,y 5]

def adjust (u v : ℤ) : Six ≃ₗ[ℤ] Six where
  toFun := shear u v
  invFun := unShear u v
  left_inv x := by
    funext i
    fin_cases i <;> simp [shear,unShear] <;> ring
  right_inv x := by
    funext i
    fin_cases i <;> simp [shear,unShear]
    ring
  map_add' x y := by
    funext i
    fin_cases i <;> simp [shear] <;> ring
  map_smul' t x := by
    funext i
    fin_cases i <;> simp [shear] <;> ring

end ProductRigidity.Torus
