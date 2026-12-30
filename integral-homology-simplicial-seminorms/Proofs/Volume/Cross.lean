module
public import Proofs.Volume.Connected
public import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

abbrev Point := ℂ × ℂ
def det (x y : Point) := x.1*y.2 - x.2*y.1

def cr (a b c d : Point) := det a c * det b d / (det a d * det b c)
def V (a b c d : Point) := D (cr a b c d)

variable {a b c d e : Point}

@[simp] lemma self_det (a : Point) : det a a = 0 := by unfold det;ring
lemma skew (a b : Point) : det a b = -det b a := by unfold det;ring
lemma plucker (a b c d : Point) : det a c*det b d - det a d*det b c = det a b*det c d := by
  unfold det;ring

lemma cross_diff (h : det a d ≠ 0) (k : det b c ≠ 0) :
    1-cr a b c d = -(det a b*det c d)/(det a d*det b c) := by
  unfold cr
  rw [← plucker a b c d]
  field_simp
  ring

@[simp] lemma D0 : D 0 = 0 := D_zero rfl
@[simp] lemma D1 : D 1 = 0 := D_zero rfl

lemma dinv (z : ℂ) : D z⁻¹ = -D z := by
  by_cases hz : z = 0
  · simp [hz]
  exact D_inv hz

lemma flip₁ (a b c d : Point) : V b a c d = -V a b c d := by
  rw [V,V,← dinv,cr,cr,inv_div,mul_comm (det b c),mul_comm (det b d)]

lemma flip₃ (a b c d : Point) : V a b d c = -V a b c d := by
  rw [V,V,← dinv,cr,cr,inv_div]

lemma flip₂ (a b c d : Point) : V a c b d = -V a b c d := by
  by_cases h : det a d = 0
  · simp [V,cr,h]
  by_cases k : det b c = 0
  · simp [V,cr,show det c b = 0 by rw [skew,k,neg_zero],k]
  rw [V,V,← D_flip,cross_diff h k,cr,skew c b,mul_neg,div_neg,neg_div]

lemma zero₁ (h : det a b = 0) : V a b c d = 0 := by rw [← neg_eq_zero,← flip₂];simp [V,cr,h]

lemma prop_first (ha : a ≠ 0) (hb : b ≠ 0) (h : det a b = 0) : V a c d e = V b c d e := by
  obtain ⟨k,hk,h₁,h₂⟩ : ∃ k : ℂ, k ≠ 0 ∧ b.1 = k*a.1 ∧ b.2 = k*a.2 := by
    unfold det at h
    by_cases h₁ : a.1 = 0
    · have h₂ : a.2 ≠ 0 := fun p => ha (Prod.ext h₁ p)
      have e : b.1 = 0 := by simpa [h₁,h₂] using h
      have t : b.2 ≠ 0 := fun p => hb (Prod.ext e p)
      exact ⟨_,div_ne_zero t h₂,by simp [e,h₁],(div_mul_cancel₀ _ h₂).symm⟩
    have e : b.1 ≠ 0 := by
      intro p
      have t : b.2 = 0 := by simpa [h₁,p] using h
      exact hb (Prod.ext p t)
    exact ⟨_,div_ne_zero e h₁,(div_mul_cancel₀ _ h₁).symm, by field_simp;linear_combination h⟩
  have he (x : Point) : det b x = k*det a x := by unfold det;rw [h₁,h₂];ring
  rw [V,V,cr,cr,he,he,mul_assoc,mul_assoc k,mul_div_mul_left _ _ hk]

end ZeroSeminorm.Vol
