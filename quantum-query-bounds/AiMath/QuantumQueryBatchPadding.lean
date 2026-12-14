module

public import AiMath.QuantumQueryBatchRealization
public import AiMath.QuantumQueryRealIsometry

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

 def retainedInclusion {n q r : ℕ} (hqr : q≤r) (S : RetainedFourier n q) : RetainedFourier n r :=
  ⟨S.1,by
    have hs : S.1.card≤q := (Finset.mem_filter.mp S.2).2
    simp [cutoff,hs.trans hqr]⟩

 theorem retainedInclusion_injective {n q r : ℕ} (hqr : q≤r) : Function.Injective (retainedInclusion (n := n) hqr) := by
  intro S T h
  exact Subtype.ext (congrArg (fun U : RetainedFourier n r => U.1) h)

noncomputable def cutoffInclusionMatrix {n q r : ℕ} (hqr : q≤r) :
    Matrix (RetainedFourier n r) (RetainedFourier n q) ℝ :=
  fun T S => if T=retainedInclusion hqr S then 1 else 0

 theorem cutoffInclusionMatrix_isometry {n q r : ℕ} (hqr : q≤r) :
    (cutoffInclusionMatrix (n := n) hqr).transpose*cutoffInclusionMatrix (n := n) hqr=1 := by
  ext S T
  simp only [Matrix.mul_apply,Matrix.transpose_apply,cutoffInclusionMatrix]
  by_cases h : S=T
  · subst T; simp
  · have hi : retainedInclusion hqr S≠retainedInclusion hqr T :=
      fun he => h (retainedInclusion_injective hqr he)
    have hz : (∑ R : RetainedFourier n r,
        (if R=retainedInclusion hqr S then (1:ℝ) else 0)*
        (if R=retainedInclusion hqr T then 1 else 0))=0 := by
      apply Finset.sum_eq_zero
      intro R hR
      by_cases hs : R=retainedInclusion hqr S
      · subst R; simp [hi]
      · simp [hs]
    simpa [Matrix.one_apply,h] using hz

 theorem padded_canonical_state {n q r : ℕ} (hqr : q≤r)
    (u : RetainedFourier n q → ℝ) (x : Cube n) :
    canonicalParallelState r (cutoffInclusionMatrix (n := n) hqr *ᵥ u) x =
      cutoffInclusionMatrix (n := n) hqr *ᵥ canonicalParallelState q u x := by
  ext T
  simp only [canonicalParallelState,Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h : T=retainedInclusion hqr S
  · subst T; simp [cutoffInclusionMatrix,retainedInclusion]
  · simp [cutoffInclusionMatrix,h]

/-- Canonical zero padding is a genuine isometric change to a larger query
budget, including a valid extension of both POVM effects. -/
theorem canonical_query_padding {n q r : ℕ} (hqr : q≤r)
    (u : RetainedFourier n q → ℝ) (hu0 : ∀ S,0≤u S) (hu : (∑ S,(u S)^2)=1)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    ∃ (v : RetainedFourier n r → ℝ)
      (F : Matrix (RetainedFourier n r) (RetainedFourier n r) ℝ),
      (∀ T,0≤v T) ∧ (∑ T,(v T)^2)=1 ∧ F.PosSemidef ∧ (1-F).PosSemidef ∧
      ∀ x,canonicalParallelAcceptance r F v x=canonicalParallelAcceptance q E u x := by
  let J := cutoffInclusionMatrix (n := n) hqr
  have hJ : J.transpose*J=1 := cutoffInclusionMatrix_isometry hqr
  have hF := real_isometry_effect_binary J hJ E hE hEc
  refine ⟨J *ᵥ u,J*E*J.transpose,?_,(real_isometry_square_sum J hJ u).trans hu,hF.1,hF.2,?_⟩
  · intro T
    change 0≤∑ S,J T S*u S
    apply Finset.sum_nonneg
    intro S hS
    exact mul_nonneg (by dsimp [J,cutoffInclusionMatrix]; split_ifs <;> norm_num) (hu0 S)
  · intro x
    change canonicalParallelState r (J *ᵥ u) x ⬝ᵥ
      ((J*E*J.transpose) *ᵥ canonicalParallelState r (J *ᵥ u) x)=_
    rw [padded_canonical_state hqr]
    exact real_isometry_effect_Born J hJ E _

#print axioms canonical_query_padding
end AiMath.Quantum
