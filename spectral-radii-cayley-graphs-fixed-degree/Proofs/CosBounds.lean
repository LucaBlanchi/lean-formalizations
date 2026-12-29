module
public import Proofs.AngleRange
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

open scoped Real

private theorem half_sin {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : x/2 ≤ sin x := by
  refine le_trans ?_ (Real.sin_ge_sub_cube hx)
  nlinarith [pow_le_one₀ hx h (n := 2),mul_le_of_le_one_left hx (pow_le_one₀ hx h (n := 2))]

theorem cos_bounds {A a b g : ℝ} (pA : 0 < A) (hA : A ≤ 1/2)
    (pa : A/2 ≤ a) (ha : a ≤ A) (pb : A/2 ≤ b) (hb : b ≤ A)
    (pg : 0 ≤ g) (he : π*(a-b) = 2*g*a*b) :
    A^3*g/2 ≤ π*(2*cos (2*b)-2*cos (2*a)) ∧
    π*(2*cos (2*b)-2*cos (2*a)) ≤ 16*A^3*g := by
  have p : 0 < a := by linarith
  have q : 0 < b := by linarith
  have h : 0 ≤ a-b := nonneg_of_mul_nonneg_right (by rw [he];positivity) Real.pi_pos
  have eq : 2*cos (2*b)-2*cos (2*a) = 4*sin (a+b)*sin (a-b) := by
    rw [show 2*b = (a+b)-(a-b) by ring,show 2*a = (a+b)+(a-b) by ring,cos_sub,cos_add (a+b) (a-b)]
    ring
  rw [eq]
  have hx := half_sin (by positivity : 0 ≤ a+b) (by linarith)
  have hy := half_sin h (by linarith)
  have hx' := Real.sin_le (by positivity : 0 ≤ a+b)
  have hy' := Real.sin_le h
  have sx : 0 ≤ sin (a+b) := by linarith
  have sy : 0 ≤ sin (a-b) := by linarith
  constructor
  · calc
      _ = A * (2*g*(A/2)*(A/2)) := by ring
      _ ≤ A * (2*g*a*b) := by gcongr
      _ = π * (4*(A/2)*((a-b)/2)) := by rw [← he];ring
      _ ≤ _ := by gcongr;linarith
  · calc
      _ ≤ π * (4*(2*A)*(a-b)) := by gcongr;linarith
      _ = 8*A * (2*g*a*b) := by rw [← he];ring
      _ ≤ 8*A * (2*g*A*A) := by gcongr
      _ = _ := by ring

end Rotor
end
end SpectralRadii.Walk
