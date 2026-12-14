module

public import AiMath.LittlewoodGaussianPoissonError

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

/-- Separate the two actual parity classes of the integer lattice. -/
def integerParityEquiv : Bool × ℤ ≃ ℤ where
  toFun p := 2*p.2+(if p.1 then 1 else 0)
  invFun j := (decide (j%2=1),j/2)
  left_inv p := by
    rcases p with ⟨b,j⟩
    cases b <;> simp <;> omega
  right_inv j := by
    dsimp
    split_ifs <;> simp_all <;> omega

noncomputable def gaussianParityTheta (a : ℝ) (b : Bool) : ℝ :=
  ∑' j : ℤ,Real.exp (-a*(2*(j:ℝ)+(if b then 1 else 0))^2)

theorem gaussianParityTheta_false (a : ℝ) :
    gaussianParityTheta a false=gaussianTheta (4*a) := by
  apply tsum_congr
  intro j
  congr 1
  simp only [Bool.false_eq_true,↓reduceIte,add_zero]
  ring

theorem gaussianTheta_parity_split {a : ℝ} (ha : 0<a) :
    gaussianTheta a=gaussianParityTheta a false+gaussianParityTheta a true := by
  let f : ℤ → ℝ := fun j => Real.exp (-a*(j:ℝ)^2)
  have hs : Summable (fun p : Bool × ℤ => f (integerParityEquiv p)) :=
    (summable_gaussian_int ha).comp_injective integerParityEquiv.injective
  have he := integerParityEquiv.tsum_eq f
  rw [hs.tsum_prod,tsum_fintype,Fintype.sum_bool] at he
  change _=gaussianTheta a at he
  rw [← he,add_comm]
  congr 1 <;> apply tsum_congr <;> intro j <;>
    simp [f,integerParityEquiv,gaussianParityTheta]

#print axioms gaussianTheta_parity_split
end AiMath.Littlewood
