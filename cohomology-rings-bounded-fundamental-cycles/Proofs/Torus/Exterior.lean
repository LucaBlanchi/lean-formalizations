module
public import Proofs.Torus.Norm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

abbrev Four := Fin 4 → ℤ
abbrev Six := Fin 6 → ℤ

/-- Columns of the automorphism, in the two copies of the basis (1,φ). -/
def columns (u v : ℤ) : Fin 4 → Four :=
  ![![1,1,0,0], ![1,2,0,0], ![u,v,1,1], ![v,u+v,1,2]]

/-- Order 12,13,14,23,24,34. -/
def pairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def alternating (x : Six) (p q : Four) : ℤ :=
  ∑ i : Fin 6, x i * (p (pairs i).1 * q (pairs i).2 - p (pairs i).2 * q (pairs i).1)

def difference (u v : ℤ) (x : Six) : Six :=
  fun i => alternating x (columns u v (pairs i).1) (columns u v (pairs i).2) - x i

def pairing (x y : Six) : ℤ :=
  x 0*y 5 - x 1*y 4 + x 2*y 3 + x 3*y 2 - x 4*y 1 + x 5*y 0

def truncate (z : Six) : Six := ![z 0, z 1, z 2, z 3, 0, 0]

def rows (u v : ℤ) (x : Six) : Six := ![
  0,
  (v-u)*x 0 + x 2 + x 3 + x 4,
  u*x 0 + x 1 + x 2 + x 3 + 2*x 4,
  (v-2*u)*x 0 + x 1 + x 2 + x 3 + 2*x 4,
  (u-v)*x 0 + x 1 + 2*x 2 + 2*x 3 + 3*x 4,
  (u^2+u*v-v^2)*x 0 + (u-v)*x 1 + (2*u-v)*x 2 - u*x 3 + (v-u)*x 4]

theorem matrix (u v : ℤ) (x : Six) : difference u v x = rows u v x := by
  funext i
  fin_cases i <;>
    simp [difference, alternating, Fin.sum_univ_succ, pairs, columns, rows] <;> ring

end ProductRigidity.Torus
