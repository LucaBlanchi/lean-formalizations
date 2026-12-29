module

public import Proofs.ShiftDet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem soft_shift [Nonempty ι] [Nonempty κ] (hg : 0 < γ) (hg' : γ < 1)
    (hb : 0 < b) (hh : h=γ/(γ+b)) (hc : ∫ t, centred h b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (F : Matrix κ ι ℂ) (hf : PosDef (F*Fᴴ))
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    {a c r t : ℝ≥0} (ha : 0 < a) (ht : 0 < t) (htr : t < r)
    (hr : (c:ℝ)-a=(1+a/γ)*r)
    (hp : (1/2:ℝ) = t*tilt (γ/(γ+t)) t r/r)
    (hu : tilt h b a = tilt (γ/(γ+t)) t 0) (hw : tilt h b c = tilt (γ/(γ+t)) t r)
    (hz : Real.log (1+b/γ) = Real.log (1+a/γ) + Real.log (1+t/γ))
    (hs : (∫ x, Real.log (normalDet h b F x) ∂Measure.pi (fun _ : ι => μ)) ≤
      E (1/2) (fun v => Real.log (normalDet h b F (twoPower a c v))))
    {e : ℝ} (he' : e=γ/(γ+t)*r/tilt (γ/(γ+t)) t r) :
    ∃ G : Matrix κ ι ℂ, rowProjection G = rowProjection F ∧ rt (Gᴴ*G) = Fintype.card ι ∧
      PosDef (G*Gᴴ) ∧ (1/2)*capGap γ (1/2) r e G ≤ powerLaw μ γ b-powerCapacity μ F := by
  obtain ⟨L,D,hd,hl,hrp,htr',hpos⟩ := shift_frame F hf hg ha hγ he
  refine ⟨L*F,hrp,htr',hpos,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card ι by positivity)
  unfold capGap
  rw [power_gap_mean hg hg' hb hh hc hi,bernoulli_representation hg hg' ht rfl htr hp he',hz]
  obtain ⟨hl1,_,_,hl2⟩ := root_parameters hg hg' hb hh
  obtain ⟨hl3,_,_,hl4⟩ := root_parameters hg hg' ht rfl
  rw [two_log_mean F hl1 hl2,hu,hw] at hs
  rw [two_log_mean _ hl3 hl4]
  have hv := E_mono (by norm_num [Density] : Density (1/2))
    (f:=fun v => Real.log (powerDet F (twoPower a c v)))
    (g:=fun v => Real.log (powerDet F (fun _ => a)) +
      Real.log (powerDet (L*F) (twoPower 0 r v)))
    (fun v => shift_log F v L hl hd hg hr)
  rw [E_add,E_const] at hv
  have hh' := power_deterministic F hg ha hγ he
  have hn : 0 ≤ ((a:ℝ)/(γ+a))^2/4 * deviation γ F :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hs,hv,hh',hn]

theorem interior_box {r : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ γ ∈ Set.Icc δ (1-δ) ∧ p ∈ Set.Icc δ (1-δ) ∧ r ∈ Set.Icc δ r := by
  let δ := min (min γ (1-γ)) (min (min p (1-p)) r)
  have he : 0 < δ := lt_min (lt_min hg (sub_pos.mpr hg')) (lt_min (lt_min hp (sub_pos.mpr hp')) hr)
  obtain ⟨⟨h1,h2⟩,⟨⟨h3,h4⟩,h5⟩⟩ := show (δ ≤ γ ∧ δ ≤ 1-γ) ∧ (δ ≤ p ∧ δ ≤ 1-p) ∧ δ ≤ r by
    rw [←le_min_iff,←le_min_iff,←le_min_iff,←le_min_iff]
  exact ⟨δ,he,⟨h1,by linarith⟩,⟨h3,by linarith⟩,h5,le_rfl⟩

end ManovaMoments
