module

public import Proofs.LowerPowers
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

theorem iid_lower (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (hv : 0 < μ {x | x ≠ b}) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      subframeLoss γ F ≤ K*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
  obtain ⟨hl,hh,_,hhb⟩ := root_parameters hg hg' hb rfl
  obtain ⟨a,c,ha,hab,hbc,hz,_,_,_,_,hs⟩ := soft_comparison hl hh hb hhb hc hi hv
  obtain ⟨r,t,ht,htr,hr,hp,hu,hw,hlog⟩ := pair_params hg hg' hb rfl hab hbc hz
  obtain ⟨hp0,hp1,hy,_⟩ := power_to_bernoulli hg hg' ht rfl htr hp rfl
  obtain ⟨δ,hd,hgδ,hpδ,hrδ⟩ := interior_box hg hg' hp0 hp1 (show (0:ℝ) < r from ht.trans htr)
  obtain ⟨_,K,_,hk,_,hk'⟩ := controls hd r
  let k := ((b:ℝ)/(γ+b))^2/4
  have hb' : (0:ℝ) < b := hb
  have hkp : 0 < k := by unfold k;positivity
  refine ⟨4*K+k⁻¹,by positivity,?_⟩
  intro ι κ _ _ _ _ _ _ F hf hγ he
  obtain ⟨G,hG,heG,hfG,hgap⟩ :=
    soft_shift hg hg' hb rfl hc hi F hf hγ he ha ht htr hr hp hu hw hlog (hs _ _ F) rfl
  have hgl := lower_cap G hd hgδ hpδ hrδ hk hk' hγ heG hfG hy
  have hdg : 0 ≤ deviation γ G := sum_nonneg fun _ _ => sq_nonneg _
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hx : deviation γ F ≤ k⁻¹*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
    rw [le_inv_mul_iff₀ hkp]
    have hs' := (iid_capacity hg hg' hb hc hi F hγ he).2
    rw [←le_sub_iff_add_le',div_le_iff₀ hn] at hs'
    rwa [mul_comm (Fintype.card ι:ℝ)]
  rw [subframeLoss,hG] at hgl
  rw [subframeLoss]
  unfold capGap at hgl hgap
  linarith only [hx,hgl,hdg,mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ K*Fintype.card ι by positivity)]

theorem iid_upper (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    {R : ℝ≥0} (hm : ∀ᵐ x ∂μ, x ≤ R) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F) ≤ K * subframeLoss γ F := by
  let r := b+R+1
  let p := b*tilt (γ/(γ+b)) b r/r
  have hr : b < r := by unfold r;exact lt_add_of_le_of_pos (le_add_of_nonneg_right (by positivity)) zero_lt_one
  have hr' : R ≤ r := by unfold r;exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  have hp : p=b*tilt (γ/(γ+b)) b r/r := rfl
  obtain ⟨hp0,hp1,hy,_⟩ := power_to_bernoulli hg hg' hb rfl hr hp rfl
  obtain ⟨δ,hd,hgδ,hpδ,hrδ⟩ := interior_box hg hg' hp0 hp1 (show (0:ℝ) < r from hb.trans hr)
  obtain ⟨C,_,hc',_,hu,_⟩ := controls hd r
  have hpr : (0:ℝ) < r := hb.trans hr
  refine ⟨p*(r*C),by positivity,?_⟩
  intro ι κ _ _ _ _ _ _ F hf hγ he
  have hg1 := bounded_power_gap hg hg' hb rfl hc hr (hm.mono fun _ hx => hx.trans hr') hp rfl F
  have hg2 := upper_cap F hd hgδ hpδ hrδ hc' hu hγ he hf hy
  unfold capGap at hg2
  linarith only [mul_le_mul_of_nonneg_left hg1 (show 0 ≤ (Fintype.card ι:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hg2 hp0.le]

end ManovaMoments
