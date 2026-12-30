module
public import Proofs.Torus.Exterior
public import Mathlib.Algebra.Module.Equiv.Defs
@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

/-- Change from split coordinates to exterior coordinates in the source. -/
def source (a b r s : ℤ) (z : Six) : Six :=
  ![z 0, z 1+s*z 3-a*z 4, z 2+r*z 3+b*z 4,
    (s-r)*z 3-(a+b)*z 4, -s*z 3+a*z 4, z 5]

def unSource (a b r s : ℤ) (x : Six) : Six :=
  ![x 0,x 1+x 4,x 2+x 3+x 4,-a*x 3-(a+b)*x 4,r*x 4-s*(x 3+x 4),x 5]

lemma source_left {a b r s : ℤ} (h : r*a+s*b=1) (z : Six) :
    unSource a b r s (source a b r s z) = z := by
  funext i
  fin_cases i <;> simp [unSource,source] <;> first | ring1 | linear_combination z 3*h | linear_combination z 4*h

lemma source_right {a b r s : ℤ} (h : r*a+s*b=1) (z : Six) :
    source a b r s (unSource a b r s z) = z := by
  funext i
  fin_cases i <;> simp [unSource,source] <;> first
    | linear_combination -z 4*h
    | linear_combination -(z 3+z 4)*h
    | linear_combination z 3*h
    | linear_combination z 4*h

def domain {a b r s : ℤ} (h : r*a+s*b=1) : Six ≃ₗ[ℤ] Six where
  toFun := source a b r s
  invFun := unSource a b r s
  left_inv := source_left h
  right_inv := source_right h
  map_add' x y := by
    funext i
    fin_cases i <;> simp [source] <;> ring
  map_smul' t x := by
    funext i
    fin_cases i <;> simp [source] <;> ring

end ProductRigidity.Torus
