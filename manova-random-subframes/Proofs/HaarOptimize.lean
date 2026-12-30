module

public import Proofs.HaarMargin
public import Proofs.Wachter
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

theorem vertex (hi : Interior γ p) (hr : p+γ ≤ 1) :
    ∃ G : ℝ, γ < G ∧ G ≤ 1 ∧
      (G-γ)*(arcMid γ p+radius γ p-G)=G*(1-G)*p := by
  let z := radius γ p/(2*(1-p))
  have hq := sub_pos.mpr hi.hq
  have hz : 0 < z := div_pos hi.r_pos (by positivity)
  have he : z*(2*(1-p)) = radius γ p := div_mul_cancel₀ _ (by positivity)
  have hs : z^2*(1-p)=γ*p*(1-γ) := by
    have hh := hi.r_sq
    rw [←he,mul_pow] at hh
    apply mul_right_cancel₀ hq.ne'
    linarith only [hh]
  refine ⟨γ+z,by linarith,?_,?_⟩
  · have hh : z^2 ≤ (1-γ)^2 := by
      apply le_of_mul_le_mul_right _ hq
      linarith only [hs,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hi.hr.le)]
    nlinarith [hi.hr]
  rw [←he,arcMid]
  linarith only [hs]

theorem optimize (hg : 0 < γ) (ht : t < 1)
    (hv : ∃ G : ℝ, γ < G ∧ G ≤ 1 ∧ G*(1-G)*p < (G-γ)*(t-G)) (hp : 0 ≤ p) :
    ∃ G R L η : ℝ, Setup G R L η ∧ L^2 ≤ t ∧ γ + R*p + 4*η*(1+R) ≤ G := by
  obtain ⟨G,hg',hg'',hc⟩ := hv
  have hG := hg.trans hg'
  have hl : G < t := by
    have hh := mul_nonneg (mul_nonneg hG.le (sub_nonneg.mpr hg'')) hp
    exact sub_pos.mp (pos_of_mul_pos_right (hh.trans_lt hc) (sub_nonneg.mpr hg'.le))
  have he := sub_pos.mpr hl
  let R := G*(1-G)/(t-G)
  have hR : G < R := (lt_div_iff₀ he).mpr (by nlinarith)
  have hR' : 0 < R := hG.trans hR
  have hm : γ+R*p < G := by
    rw [add_comm,←lt_sub_iff_add_lt]
    unfold R
    rw [div_mul_eq_mul_div,div_lt_iff₀ he]
    exact hc
  have hq : 0 < 4*(1+R) := by positivity
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min zero_lt_one
    (div_pos (sub_pos.mpr hm) hq))
  have hv := hG.trans hl
  have hw := Real.sq_sqrt hv.le
  refine ⟨G,R,Real.sqrt t,η,⟨hG,by rwa [hw],Real.sqrt_pos.mpr hv,by nlinarith,
    hη,(lt_min_iff.mp hη').1,?_,hR⟩,hw.le,?_⟩
  · rw [hw,show R*(t-G)=G*(1-G) from div_mul_cancel₀ _ he.ne']
  linarith only [(lt_div_iff₀ hq).mp (lt_min_iff.mp hη').2]


end Haar

end ManovaMoments
