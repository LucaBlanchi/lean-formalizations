module

public import AiMath.QuantumGSWProjection
public import AiMath.QuantumSOSMinimax

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signing distribution is constructed, not postulated. This is the
finite-dimensional SOS upper estimate for any constant-diagonal projection. -/
theorem negativeMass_projection_upper (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P)
    (g : ℝ) (hg : 0<g) (hg1 : g≤1) (hd : ∀ i,P i i=1-g)
    (l : ι → ℝ) (hl1 : absoluteMass l=1)
    (hdual : ∀ p,isSOS (LinearMap.range P.mulVecLin) p → 0≤pairing l p) :
    negativeMass l≤g^2/(g^2+(1-g)^2) := by
  classical
  let R : Matrix ι ι ℝ := 1-P
  have hRt : R.transpose=R := by simp [R,hPt]
  have hR : R*R=R := by
    dsimp [R]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP]
    abel
  have hRd : ∀ i,R i i=g := by intro i; simp [R,hd i]
  obtain ⟨w,z,hw,hw1,hzn,hzp,hr⟩ :=
    projection_signing_distribution R hRt hR g hg hRd (fun i => l i<0)
  apply negativeMass_bound_of_signing w l z (fun b => R *ᵥ z b)
    (fun b => P *ᵥ z b) g hw hw1 hg hg1 hl1
  · intro i hi b
    exact hzn b i hi
  · intro i hi b
    exact hzp b i (not_lt.mpr hi)
  · intro b i
    simp [R,Matrix.sub_mulVec,Matrix.one_mulVec]
  · exact hr
  · intro b
    apply (dual_sos_iff_squares (LinearMap.range P.mulVecLin) l).mp hdual
    exact ⟨z b,rfl⟩

#print axioms negativeMass_projection_upper
end AiMath.Quantum
