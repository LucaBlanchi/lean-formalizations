module

public import AiMath.QuantumRandomSOS
public import AiMath.QuantumProbabilitySigns
public import AiMath.QuantumMatrixProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rank-one frame atom associated with one column of a projection. -/
def projectionFrameAtom (R : Matrix ι ι ℝ) (i : ι) : Matrix ι ι ℝ :=
  fun j k => R j i * R i k

 theorem projectionFrameAtom_transpose (R : Matrix ι ι ℝ) (ht : R.transpose=R) (i : ι) :
    (projectionFrameAtom R i).transpose = projectionFrameAtom R i := by
  have h (j k) : R k j=R j k := congrArg (fun M : Matrix ι ι ℝ => M j k) ht
  ext j k
  simp only [transpose_apply,projectionFrameAtom]
  rw [h k i,h i j]
  ring

 theorem projectionFrameAtom_square (R : Matrix ι ι ℝ) (hr : R*R=R) (i : ι) :
    projectionFrameAtom R i * projectionFrameAtom R i = (R i i) • projectionFrameAtom R i := by
  ext j k
  change (∑ l, (R j i*R i l)*(R l i*R i k)) = R i i*(R j i*R i k)
  have he : ∑ l,R i l*R l i = R i i := congrArg (fun M : Matrix ι ι ℝ => M i i) hr
  calc
    _ = (R j i*R i k)*(∑ l,R i l*R l i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [he]; ring

 theorem projectionFrameAtom_sum (R : Matrix ι ι ℝ) (hr : R*R=R) :
    (∑ i,projectionFrameAtom R i)=R := by
  ext j k
  simpa only [Matrix.sum_apply,projectionFrameAtom,Matrix.mul_apply] using
    congrArg (fun M : Matrix ι ι ℝ => M j k) hr

 theorem projectionFrameAtom_variance (R : Matrix ι ι ℝ) (hr : R*R=R)
    (γ : ℝ) (hd : ∀ i, R i i=γ) :
    (∑ i,projectionFrameAtom R i*projectionFrameAtom R i)=γ • R := by
  simp_rw [projectionFrameAtom_square R hr,hd]
  rw [← Finset.smul_sum,projectionFrameAtom_sum R hr]

 theorem projectionFrameAtom_variance_bound (R : Matrix ι ι ℝ) (ht : R.transpose=R) (hr : R*R=R)
    (γ : ℝ) (hγ : 0 ≤ γ) (hd : ∀ i, R i i=γ) :
    (γ • (1:Matrix ι ι ℝ) - ∑ i,projectionFrameAtom R i*projectionFrameAtom R i).PosSemidef := by
  rw [projectionFrameAtom_variance R hr γ hd,← smul_sub]
  have ht' : (1-R).transpose=1-R := by simp [ht]
  have hr' : (1-R)*(1-R)=1-R := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hr]
    abel
  have hh := Matrix.posSemidef_conjTranspose_mul_self (1-R)
  have hR : (1-R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,ht',hr'] using hh
  exact hR.smul hγ

/-- The compressed diagonal Rademacher series associated with the frame. -/
noncomputable def projectionSignMatrix (R : Matrix ι ι ℝ) (f : ι → Bool) : Matrix ι ι ℝ :=
  R * diagonal (fun i => fairSign (f i)) * R

 theorem projectionSignMatrix_sum (R : Matrix ι ι ℝ) (f : ι → Bool) :
    projectionSignMatrix R f = ∑ i, fairSign (f i) • projectionFrameAtom R i := by
  ext j k
  change (∑ i,(R*diagonal (fun i => fairSign (f i))) j i*R i k) = _
  simp only [Matrix.mul_diagonal,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,projectionFrameAtom]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Only the upper quadratic bound is needed for the true level set. -/
theorem levelFrameGood_of_projectionSignMatrix (R : Matrix ι ι ℝ) (ht : R.transpose=R)
    (f : ι → Bool)
    (hX : ∀ y, y ⬝ᵥ (projectionSignMatrix R f *ᵥ y) ≤ (1/2:ℝ)*(y ⬝ᵥ y)) :
    levelFrameGood R f true := by
  intro y hy
  have he : y ⬝ᵥ (projectionSignMatrix R f *ᵥ y) =
      y ⬝ᵥ (diagonal (fun i => fairSign (f i)) *ᵥ y) := by
    have hh := Matrix.dotProduct_transpose_mulVec R y (diagonal (fun i => fairSign (f i)) *ᵥ y)
    rw [ht,hy] at hh
    rw [projectionSignMatrix,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hy]
    simpa only [dotProduct_comm] using hh
  have hx := hX y
  rw [he] at hx
  have hs : y ⬝ᵥ (diagonal (fun i => fairSign (f i)) *ᵥ y) =
      y ⬝ᵥ y-2*(y ⬝ᵥ (diagonal (fun i => if f i=true then (1:ℝ) else 0) *ᵥ y)) := by
    simp only [dotProduct,Matrix.mulVec_diagonal,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases f i <;> simp [fairSign] <;> ring
  rw [hs] at hx
  linarith

#print axioms projectionFrameAtom_variance_bound
#print axioms levelFrameGood_of_projectionSignMatrix
end AiMath.Quantum
