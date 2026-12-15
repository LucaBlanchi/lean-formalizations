module

public import Matrices.QuarticFibers
public import Matrices.CubicSubpower

@[expose] public section

namespace Matrices
open Polynomial Finset
open scoped Classical
noncomputable section

def QuarticInvariantBad (b d : ℤ) : Prop :=
  (∃ z : ℤ, z^2 = d) ∨ ∃ z : ℤ, z^2 = d * (b^2 - 4*d)

theorem quartic_norm_identity {b d z : ℤ} (hz : z^2 = d * (b^2 - 4*d)) :
    BinaryNorm.norm 16 (8*d-b^2,z) = b^4 := by
  unfold BinaryNorm.norm
  dsimp only
  rw [hz];ring

theorem quartic_invariant_fiber {M : ℝ} (hm : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ {b : ℤ}, |(b:ℝ)| ≤ M*T^2 →
      ∀ s : Finset ℤ, (∀ d ∈ s, |(d:ℝ)| ≤ M*T^4 ∧ QuarticInvariantBad b d) →
      (s.card : ℝ) ≤ C*T^2 := by
  obtain ⟨C,hC,h⟩ := BinaryNorm.norm_equation_bound 16 (by decide) 8
    (show (0:ℝ) ≤ M^4 by positivity) (show (0:ℝ)<2 by norm_num)
  refine ⟨3*M+C,by positivity,?_⟩
  intro T ht b hb s hs
  let p (d : ℤ) := ∃ z : ℤ, z^2 = d
  have h₁ : s.filter p ⊆ (intInterval (M*T^2)).image (fun z => z^2) := by
    intro d hd
    obtain ⟨hd,hz⟩ := mem_filter.mp hd
    obtain ⟨z,hz⟩ := hz
    refine mem_image.mpr ⟨z,mem_intInterval.mpr ?_,hz⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← Int.cast_pow,hz]
    refine ((le_abs_self _).trans (hs _ hd).1).trans ?_
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card h₁).trans card_image_le)
  have h₁' := hc.trans (intInterval_card_bound (one_le_mul_of_one_le_of_one_le hm
    (one_le_pow₀ ht))).2
  let t := s.filter fun d => ¬p d
  have hz (d : t) : ∃ z : ℤ, z^2 = d.val * (b^2-4*d.val) :=
    (hs _ (mem_filter.mp d.property).1).2.resolve_left (mem_filter.mp d.property).2
  choose z hz using hz
  let f (d : t) := (8*d.val-b^2,z d)
  have hi : Function.Injective f := by
    intro d e hde
    have hh : 8*d.val-b^2 = 8*e.val-b^2 := congrArg Prod.fst hde
    exact Subtype.ext (by linarith)
  have hb' : ((b^4 : ℤ) : ℝ) ≤ M^4*T^8 := by
    rw [Int.cast_pow,← show |(b:ℝ)|^4=(b:ℝ)^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]]
    exact (pow_le_pow_left₀ (abs_nonneg _) hb 4).trans_eq (by ring)
  have h₂ := h ht hb' (univ.image f) (by
    intro u hu
    obtain ⟨d,_,rfl⟩ := mem_image.mp hu
    exact quartic_norm_identity (hz d))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,Real.rpow_two] at h₂
  rw [← card_filter_add_card_filter_not p,Nat.cast_add]
  exact (add_le_add h₁' h₂).trans_eq (by ring)

theorem centeredEven_coeff_bound {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) :
    |(quarticB A : ℝ)| ≤ 16777216*T^2 ∧ |(quarticD A : ℝ)| ≤ 16777216*T^4 := by
  have hh := factor_coefficient_bound (A := quarticCenter A) (by positivity)
    (quarticCenter_bound hb) (quarticCenter A).charpoly_monic (dvd_refl _)
  have h₂ := hh 2
  have h₀ := hh 0
  norm_num [mul_pow] at h₂ h₀
  unfold quarticB quarticD
  constructor <;> nlinarith [sq_nonneg T]

theorem centeredEven_same_poly {A B : IntSquare 4} (ha : CenteredEven A)
    (hb : CenteredEven B) (ht : A.trace = B.trace) (h₂ : quarticB A = quarticB B)
    (h₀ : quarticD A = quarticD B) : A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  apply Polynomial.funext
  intro x
  have hh := centeredEven_eval ha x
  rw [ht,h₂,h₀] at hh
  exact mul_left_cancel₀ (by norm_num : (256:ℚ) ≠ 0) (hh.trans (centeredEven_eval hb x).symm)

end
end Matrices
