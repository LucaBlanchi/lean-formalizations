module

public import Proofs.HaarAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

omit [FiniteDimensional ℝ E] in
theorem aligned (hA : A ≠ ⊥) (hx : x ∈ A) :
    ∃ w ∈ A, ‖w‖=1 ∧ ‖x‖ • w = x := by
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ A, y ≠ (0:E) ∧ (x=0 ∨ y=x) := by
    by_cases hh : x=0
    · obtain ⟨y,hy,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
      exact ⟨y,hy,hz,Or.inl hh⟩
    exact ⟨x,hx,hh,Or.inr rfl⟩
  have hn := norm_pos_iff.mpr hy'.1
  refine ⟨‖y‖⁻¹ • y,A.smul_mem _ hy,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  rcases hy'.2 with h|h
  · rw [h,norm_zero,zero_smul]
  rw [←h,smul_inv_smul₀ hn.ne']

theorem axis_allow (T : Rot E) (hu : ‖u‖=1) (hy : y ∈ B)
    (w : rest u) (hw : ‖along T u B‖ • w = along T u B)
    (he : energy B (act T u) ≤ d) (hd : d<1) :
    ⟪act T u,y⟫^2 ≤ d*(⟪act T u,y⟫^2 + ⟪w,cut u (act T⁻¹ y)⟫^2) := by
  have hh := axis_inner T hu hy
  rw [←hw,real_inner_smul_left] at hh
  have hp := congrArg (fun z : ℝ => z^2) hh
  rw [mul_pow,mul_pow,axis_sq T hu] at hp
  have hl := sub_pos.mpr (he.trans_lt hd)
  apply le_of_mul_le_mul_left _ hl
  linarith only [hp,mul_le_mul_of_nonneg_right he
    (mul_nonneg hl.le (add_nonneg (sq_nonneg ⟪act T u,y⟫)
      (sq_nonneg ⟪w,cut u (act T⁻¹ y)⟫)))]

theorem target_ne (T : Rot E) (hu : ‖u‖=1) (hb : B≠⊥)
    (he : energy B (act T u) ≤ d) (hd : d<1) :
    target T u B ≠ ⊥ := by
  intro ht
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hw := along_mem T u B
  rw [ht,Submodule.mem_bot] at hw
  have hh := axis_allow T hu hy 0 (by rw [smul_zero,hw]) he hd
  simp only [inner_zero_left,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hh
  have hz := target_mem T u hy
  rw [ht,Submodule.mem_bot] at hz
  have hv := cut_norm hu (act T⁻¹ y)
  rw [hz,norm_zero,norm_act,←act_adj] at hv
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy')]

end Haar

end ManovaMoments
