module

public import Matrices.PrescribedGaussCover
public import Matrices.FrobBlocks
public import Matrices.FrobCube
public import Matrices.FrobReindex
public import Matrices.WeightedSylvester

@[expose] public section
namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def orb (A G : Matrix ι ι ℝ) := G*A*G⁻¹

theorem orb_permute (A G : Matrix ι ι ℝ) (hg : G.det ≠ 0) (e : Equiv.Perm ι) :
    frob (orb A (G.submatrix e id)) = frob (orb A G) := by
  have hi : (G.submatrix e id)⁻¹ = G⁻¹.submatrix id e := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)]
    simp
  unfold orb
  have he : G.submatrix e id * A = (G * A).submatrix e id :=
    (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm
  rw [hi,he,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, frob_submatrix_equiv]

def twist (Z : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 Z 1

theorem twist_frob {Z : Matrix κ ι ℝ} (hz : Z ∈ smallTwist κ ι)
    :
    frob (twist Z) ≤ Fintype.card (ι ⊕ κ) := by
  have h : ∀ i j, |twist Z i j| ≤ 1 := by
    rintro (i|i) (j|j)
    · simp [twist,Matrix.one_apply];split <;> simp
    · simp [twist]
    · exact hz i j
    simp [twist,Matrix.one_apply];split <;> simp
  simpa only [← sq,Real.sqrt_sq (Nat.cast_nonneg _),mul_one] using frob_le_of_entries zero_le_one h

theorem gauss_orb (A P : Matrix ι ι ℝ) (B Q : Matrix κ κ ℝ)
    (Z : Matrix κ ι ℝ) (U : Matrix ι κ ℝ)
    (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    twist (-Z) * orb (fromBlocks A 0 0 B) (gauss P Z (U*Q) Q) * twist Z =
      fromBlocks (orb A P) (U*orb B Q-orb A P*U) 0 (orb B Q) := by
  let G := gauss P Z (U*Q) Q
  have hg : G.det ≠ 0 := by unfold G;rw [det_gauss];exact mul_ne_zero hp hq
  have hh : twist Z * fromBlocks P (U*Q) 0 Q = G := by
    simp [twist,G,gauss,fromBlocks_multiply]
  have hi : G⁻¹ * twist Z = fromBlocks P⁻¹ (-P⁻¹*U) 0 Q⁻¹ := by
    apply (G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hg)).mul_left_cancel
    rw [← Matrix.mul_assoc,mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hg),
      Matrix.one_mul,← hh,Matrix.mul_assoc,fromBlocks_multiply]
    simp [← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq),Matrix.mul_assoc U Q Q⁻¹]
  have hl : twist (-Z) * G = fromBlocks P (U*Q) 0 Q := by
    rw [← hh,← Matrix.mul_assoc]
    simp [twist,fromBlocks_multiply]
  change twist (-Z) * (G*fromBlocks A 0 0 B * G⁻¹) * twist Z = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc _ G⁻¹,hi]
  simp [fromBlocks_multiply,orb,Matrix.mul_assoc,sub_eq_add_neg,add_comm]


theorem gauss_bound {A P : Matrix ι ι ℝ} {B Q : Matrix κ κ ℝ}
    {Z : Matrix κ ι ℝ} {U : Matrix ι κ ℝ} (hz : Z ∈ smallTwist κ ι)
    (e : Equiv.Perm (ι ⊕ κ)) {T : ℝ}
    (hd : ((gauss P Z (U*Q) Q).submatrix e id).det ≠ 0)
    (ht : frob (orb (fromBlocks A 0 0 B) ((gauss P Z (U*Q) Q).submatrix e id)) ≤ T) :
    let R := (Fintype.card (ι ⊕ κ) : ℝ)^2 * T
    P.det ≠ 0 ∧ Q.det ≠ 0 ∧ frob (orb A P) ≤ R ∧ frob (orb B Q) ≤ R ∧
      frob (U*orb B Q-orb A P*U) ≤ R := by
  let G := gauss P Z (U*Q) Q
  have hg : G.det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [← abs_det_submatrix_equiv_equiv e (Equiv.refl _) G]
    exact abs_ne_zero.mpr hd
  rw [orb_permute _ _ hg] at ht
  unfold G at hg
  rw [det_gauss] at hg
  have hp := left_ne_zero_of_mul hg
  have hq := right_ne_zero_of_mul hg
  have hn : -Z ∈ smallTwist κ ι := by
    intro i j
    rw [Matrix.neg_apply,abs_neg]
    exact hz i j
  have h := (frob_mul_le (twist (-Z) * orb (fromBlocks A 0 0 B) G) (twist Z)).trans
    (mul_le_mul ((frob_mul_le _ _).trans (mul_le_mul (twist_frob hn) ht
      (frob_nonneg _) (by positivity))) (twist_frob hz) (frob_nonneg _)
      (mul_nonneg (by positivity) ((frob_nonneg _).trans ht)))
  unfold G at h
  rw [gauss_orb _ _ _ _ _ _ hp hq,mul_right_comm _ T,← sq] at h
  exact ⟨hp,hq,(frob_le_fromBlocks₁₁ _ _ _ _).trans h,(frob_le_fromBlocks₂₂ _ _ _ _).trans h,
    (frob_le_fromBlocks₁₂ _ _ _ _).trans h⟩

end
end Matrices.Prescribed
