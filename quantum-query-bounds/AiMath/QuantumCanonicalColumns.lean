module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

noncomputable def columnMass (V : Matrix ι κ ℂ) (S : κ) : ℝ :=
  ∑ i, Complex.normSq (V i S)
noncomputable def columnWeight (V : Matrix ι κ ℂ) (S : κ) : ℝ :=
  Real.sqrt (columnMass V S)
noncomputable def normalizedColumns (V : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  V*Matrix.diagonal (fun S => ((columnWeight V S : ℂ))⁻¹)

 theorem columnMass_nonneg (V : Matrix ι κ ℂ) (S : κ) : 0 ≤ columnMass V S :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
 theorem columnWeight_nonneg (V : Matrix ι κ ℂ) (S : κ) : 0 ≤ columnWeight V S :=
  Real.sqrt_nonneg _
 theorem columnWeight_sq (V : Matrix ι κ ℂ) (S : κ) :
    (columnWeight V S)^2=columnMass V S := Real.sq_sqrt (columnMass_nonneg V S)

 theorem column_eq_zero_of_weight_eq_zero (V : Matrix ι κ ℂ) (S : κ)
    (hS : columnWeight V S=0) (i : ι) : V i S=0 := by
  have hm := columnWeight_sq V S
  rw [hS,zero_pow (by decide : 2 ≠ 0)] at hm
  have hi : Complex.normSq (V i S) ≤ columnMass V S :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (V j S)) (Finset.mem_univ i)
  apply Complex.normSq_eq_zero.mp
  exact le_antisymm (by linarith) (Complex.normSq_nonneg _)

/-- The diagonal Gram matrix is derived from actual orthogonal columns. -/
theorem orthogonal_columns_gram (V : Matrix ι κ ℂ)
    (horth : ∀ S T, S ≠ T → ∑ i, star (V i S)*V i T=0) :
    V.conjTranspose*V=Matrix.diagonal (fun S => (columnMass V S : ℂ)) := by
  ext S T
  by_cases h : S=T
  · subst T
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,
      columnMass,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.normSq_eq_conj_mul_self.symm
  · simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ h]
      using horth S T h

/-- Zero columns need no arbitrary orthonormal fillers: their weight vanishes. -/
theorem normalizedColumns_factor (V : Matrix ι κ ℂ) :
    V=normalizedColumns V*Matrix.diagonal (fun S => (columnWeight V S : ℂ)) := by
  ext i S
  simp only [Matrix.mul_diagonal,normalizedColumns]
  by_cases h : columnWeight V S=0
  · simp [h,column_eq_zero_of_weight_eq_zero V S h i]
  · have hc : (columnWeight V S : ℂ) ≠ 0 := by exact_mod_cast h
    field_simp

/-- The normalized-column map is an isometry on its active coordinates and
zero on the inactive coordinates. -/
theorem normalizedColumns_gram (V : Matrix ι κ ℂ)
    (horth : ∀ S T, S ≠ T → ∑ i, star (V i S)*V i T=0) :
    (normalizedColumns V).conjTranspose*normalizedColumns V =
      Matrix.diagonal (fun S => if columnWeight V S=0 then (0:ℂ) else 1) := by
  let D := Matrix.diagonal (fun S => ((columnWeight V S : ℂ))⁻¹)
  have hD : D.conjTranspose=D := by simp [D,Matrix.diagonal_conjTranspose]
  have he : (normalizedColumns V).conjTranspose*normalizedColumns V=
      D*(V.conjTranspose*V)*D := by
    change (V*D).conjTranspose*(V*D)=_
    rw [Matrix.conjTranspose_mul,hD]
    simp only [Matrix.mul_assoc]
  rw [he,orthogonal_columns_gram V horth]
  dsimp [D]
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext S
  by_cases h : columnWeight V S=0
  · simp [h]
  · simp only [if_neg h]
    have hc : (columnWeight V S : ℂ) ≠ 0 := by exact_mod_cast h
    have hs : ((columnWeight V S : ℂ))^2=(columnMass V S : ℂ) := by
      exact_mod_cast columnWeight_sq V S
    rw [← hs]
    field_simp

#print axioms normalizedColumns_factor
#print axioms normalizedColumns_gram
end AiMath.Quantum
