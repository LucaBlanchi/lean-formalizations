module

public import AiMath.QuantumQueryParityFrame
public import AiMath.QuantumQueryInterrogationUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def parityDoubleProjection (n q : ℕ) : Matrix (EvenCube n) (EvenCube n) ℝ :=
  (walshSubsetProjection (doubleFrequencies n q)).submatrix Subtype.val Subtype.val

noncomputable def parityRestrictedProjection (n q : ℕ) : Matrix (EvenCube n) (EvenCube n) ℝ :=
  (cutoffMatrix n q).submatrix Subtype.val Subtype.val

 theorem parityFrame_factor_matrix (n q : ℕ) (i : Fin n) :
    parityFrame n q i*(parityFrame n q i).transpose=parityDoubleProjection n q := by
  ext x y
  exact parityFrame_factor n q i x y

 theorem parityDoubleProjection_symmetric (n q : ℕ) :
    (parityDoubleProjection n q).transpose=parityDoubleProjection n q := by
  simp [parityDoubleProjection,walshSubsetProjection_symmetric]

 theorem parityDoubleProjection_idempotent (n q : ℕ) (i : Fin n) :
    parityDoubleProjection n q*parityDoubleProjection n q=parityDoubleProjection n q := by
  rw [← parityFrame_factor_matrix n q i]
  calc
    _ = parityFrame n q i*((parityFrame n q i).transpose*parityFrame n q i)*(parityFrame n q i).transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [parityFrame_orthonormal,Matrix.mul_one]

/-- The actual matrix identity used in §1's parity restriction. -/
theorem parityRestrictedProjection_formula (n q : ℕ) (hq : n/2≤q) :
    parityRestrictedProjection n q=(1/2:ℝ) • (1+parityDoubleProjection n q) := by
  ext x y
  have hh := parity_projection_identity n q hq x y
  change cutoffMatrix n q x.1 y.1=(1/2:ℝ)*
    ((1 : Matrix (EvenCube n) (EvenCube n) ℝ) x y+
      walshSubsetProjection (doubleFrequencies n q) x.1 y.1)
  linarith

 theorem parityDoubleProjection_diagonal (n q : ℕ) (hq : n/2≤q) (x : EvenCube n) :
    parityDoubleProjection n q x x=2*retainedFraction n q-1 := by
  have hh := parity_projection_identity n q hq x x
  have hdiag : cutoffMatrix n q x.1 x.1=retainedFraction n q :=
    cutoffKernel_diagonal n q x.1
  rw [Matrix.one_apply_eq,hdiag] at hh
  change walshSubsetProjection (doubleFrequencies n q) x.1 x.1=2*retainedFraction n q-1
  linarith

/-- The explicit isotropic frame has the constant squared row norm θ=2α−1.
This is the actual row-size hypothesis needed by the frame partition theorem. -/
theorem parityFrame_row_square_sum (n q : ℕ) (i : Fin n) (hq : n/2≤q) (x : EvenCube n) :
    (∑ S : DoubleRepresentative n q i,(parityFrame n q i x S)^2)=2*retainedFraction n q-1 := by
  have hh := congrArg (fun M : Matrix (EvenCube n) (EvenCube n) ℝ => M x x)
    (parityFrame_factor_matrix n q i)
  have he : (∑ S : DoubleRepresentative n q i,(parityFrame n q i x S)^2)=parityDoubleProjection n q x x := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using hh
  exact he.trans (parityDoubleProjection_diagonal n q hq x)

 theorem evenCube_real_card (n : ℕ) (hn : 0<n) :
    (Fintype.card (EvenCube n):ℝ)=(2:ℝ)^n/2 := by
  have hh := evenCube_sum n (fun _ => (1:ℝ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (evenInputs_card n hn)

#print axioms parityRestrictedProjection_formula
#print axioms parityFrame_row_square_sum
end AiMath.Quantum
