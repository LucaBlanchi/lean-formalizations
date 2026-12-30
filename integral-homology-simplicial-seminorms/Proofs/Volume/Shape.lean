module
public import Proofs.Volume.Lob

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

/-- Volume function in the cross-ratio variable. -/
def D (z : ℂ) : ℝ := angle z - angle (1-z) + angle ((1-z)/z)

lemma D_zero {z : ℂ} (h : z.im = 0) : D z = 0 := by
  rw [D,angle_real h,angle_real (by simp [h]),angle_real (by simp [Complex.div_im,h])]
  ring

lemma D_bound : ∃ C : ℝ, 0 < C ∧ ∀ z, |D z| ≤ C := by
  obtain ⟨C,hC,h⟩ := angle_bound
  refine ⟨3*C+1,by positivity,?_⟩
  intro z
  have t := abs_le.mp (h z)
  have s := abs_le.mp (h (1-z))
  have u := abs_le.mp (h ((1-z)/z))
  rw [D,abs_le]
  constructor <;> linarith

variable {z : ℂ}

lemma D_cont (h : z ≠ 0) (k : 1-z ≠ 0) : ContinuousAt D z := by
  have h₀ : ContinuousAt (fun z : ℂ => 1-z) z := continuousAt_const.sub continuousAt_id
  have t : ContinuousAt (fun z : ℂ => (1-z)/z) z := h₀.div continuousAt_id h
  have e := (angle_cont (div_ne_zero k h)).comp (f:=fun z : ℂ => (1-z)/z) t
  exact ((angle_cont h).sub ((angle_cont k).comp h₀)).add e

lemma D_flip (z : ℂ) : D (1-z) = - D z := by
  rw [D,D,sub_sub_cancel,← inv_div,angle_inv]
  ring

lemma D_inv (h : z ≠ 0) : D z⁻¹ = -D z := by
  have t : 1-z⁻¹ = -((1-z)/z) := by field_simp;ring
  have s : (1-z⁻¹)/z⁻¹ = -(1-z) := by field_simp;ring
  rw [D,D,s,t,angle_inv,angle_neg,angle_neg]
  ring

end ZeroSeminorm.Vol
