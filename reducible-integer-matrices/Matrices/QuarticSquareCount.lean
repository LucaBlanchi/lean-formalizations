module

public import Matrices.QuarticSquareBox
public import Matrices.QuarticCurveCount

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

theorem square_charpoly_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ ¬CenteredEven A ∧
        SquareResolvent (quarticB A) (quarticC A) (quarticD A)) →
      ((s.image Matrix.charpoly).card : ℝ) ≤ C*T^6*T^ε := by
  obtain ⟨C,hC,h⟩ := BinaryNorm.norm_equation_bound 27 (by decide) 12
    (show (0:ℝ) ≤ 4*(36*16777216+3*16777216^2)^3 by norm_num) (half_pos he)
  obtain ⟨D,hD,hd⟩ := curve_count (half_pos he) (show (1:ℝ) ≤ 16777216 by norm_num)
  refine ⟨36*(36*16777216+3*16777216^2)*C*D,by positivity,?_⟩
  intro T ht s hs
  have ht' : 0 < T := by linarith
  let U := s.image Matrix.charpoly
  have he' (f : U) : ∃ A ∈ s, A.charpoly = f.val := mem_image.mp f.property
  choose A ha he' using he'
  let F (f : U) := ((A f).trace,P (quarticB (A f)) (quarticD (A f)))
  let H (f : U) := (quarticB (A f),quarticC (A f))
  choose z hz using fun f : U => (hs _ (ha f)).2.2
  let G (f : U) := (z f,Q (quarticB (A f)) (quarticC (A f)) (quarticD (A f)))
  have hb (p : ℤ × ℤ) (hp : p ∈ invariantBox T) :
      ((univ.filter (fun f => F f = p)).card : ℝ) ≤ C*T^(ε/2)*(D*T^(1+ε/2)) := by
    let V := univ.filter (fun f => F f = p)
    have hv (f) (hf : f ∈ V) : F f = p := (mem_filter.mp hf).2
    have hg : ((V.image G).card:ℝ) ≤ C*T^(ε/2) := by
      apply h (by linarith) (invariantBox_norm hp)
      intro u hu
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
      exact (hz f).trans (by rw [← hv f hf])
    refine (fiber_card_real V (V.image G) G (fun f hf => mem_image_of_mem G hf)
      (D*T^(1+ε/2)) ?_).trans (mul_le_mul_of_nonneg_right hg (by positivity))
    intro q _
    let W := V.filter (fun f => G f = q)
    have hw (f) (hf : f ∈ W) := hv f (mem_filter.mp hf).1
    have hi : Set.InjOn H (W : Set U) := by
      intro f hf g hg hh
      have h₁ := (hw f hf).trans (hw g hg).symm
      have h₂ := Prod.mk.inj hh
      have h₃ : quarticD (A f) = quarticD (A g) := by
        have h₄ := (Prod.mk.inj h₁).2
        unfold P at h₄
        rw [h₂.1] at h₄
        linarith
      exact Subtype.ext ((he' f).symm.trans ((quartic_same_poly (Prod.mk.inj h₁).1
        h₂.1 h₂.2 h₃).trans (he' g)))
    change (W.card:ℝ) ≤ _
    rw [← card_image_of_injOn hi]
    apply hd ht (curveEquation p.2 q.2) (curveEquation_degree _ _)
    intro w hw'
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw'
    obtain ⟨h₁,h₂,_⟩ := coefficient_bounds ht'.le (hs _ (ha f)).1
    refine ⟨?_,fun hzero => (hs _ (ha f)).2.1 (quarticC_zero hzero),?_,?_⟩
    · rw [← hw f hf,← (mem_filter.mp hf).2]
      exact curveEquation_eval _ _ _
    · rw [mul_pow];exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · rw [mul_pow];exact h₂.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hu (f : U) (_ : f ∈ univ) : F f ∈ invariantBox T :=
    invariantBox_mem ht'.le (hs _ (ha f)).1
  have hsum := fiber_card_real univ (invariantBox T) F hu _ hb
  rw [card_univ,Fintype.card_coe] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (invariantBox_card ht) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add ht',Real.rpow_one,show T^ε = T^(ε/2)*T^(ε/2) by
    rw [← Real.rpow_add ht',add_halves]]
  ring

end
end Matrices.Quartic
