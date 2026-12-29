module
public import Proofs.Contrast
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments.UniformPower
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}
open Filter Topology
variable (hd : 0 < δ) (hm : 0 < μ {x | 0 < x})
include hd hm

theorem scale_bound :
    ∃ k : ℝ, 0 < k ∧ ∀ u : Point μ δ, k ≤ ((root u:ℝ)/(ratio u+root u))^2/4 := by
  let _ := graph_compact μ hd
  have hc := root_real hd hm
  obtain ⟨k,_,hp,_,hb⟩ := bounded_pos (((hc.div (ratio_cont.add hc) (fun u =>
    (add_pos_of_pos_of_nonneg (parameters hd hm u).1 (root u).2).ne')).pow 2).div_const 4)
    (fun u => by
      change 0 < ((root u:ℝ)/(ratio u+root u))^2/4
      have := (parameters hd hm u).1
      have h : (0:ℝ) < root u := root_pos hd hm u
      positivity)
  exact ⟨k,hp,fun u => (hb u).1⟩

variable (hv : ∀ b : ℝ≥0, 0 < μ {x | x ≠ b})
include hv

theorem lower (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      subframeLoss γ F ≤ K*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
  obtain ⟨k,hkp,hk0⟩ := scale_bound hd hm
  obtain ⟨w,R,hw0,_,hr0⟩ := radius_box hd hm hv
  let d := min δ (min w (1/2))
  have hd0 : 0 < d := lt_min hd (lt_min hw0 (by norm_num))
  obtain ⟨_,K,_,hk,_,hk'⟩ := controls hd0 R
  refine ⟨4*K+k⁻¹,by positivity,?_⟩
  intro γ b hgδ hb hc ι κ _ _ _ _ _ _ F hf hγ he
  have hg := hd.trans_le hgδ.1
  have hg' := hgδ.2.trans_lt (by linarith : 1-δ < 1)
  obtain ⟨u,eg,eb⟩ := locate hd hgδ hb hc
  have hscale := hk0 u
  rw [eg,eb] at hscale
  have hg1 : γ ∈ Set.Icc d (1-d) := ⟨(min_le_left ..).trans hgδ.1,
    hgδ.2.trans (sub_le_sub_left (min_le_left ..) _)⟩
  have hp1 : (1/2:ℝ) ∈ Set.Icc d (1-d) := by
    have := (min_le_right δ (min w (1/2))).trans (min_le_right ..)
    exact ⟨this,by unfold d; linarith⟩
  obtain ⟨hl,hh,_,hhb⟩ := root_parameters hg hg' hb rfl
  obtain ⟨a,c,ha,hab,hbc,hz,_,_,ha0,hc0,hs⟩ := soft_comparison hl hh hb hhb hc hi (hv _)
  obtain ⟨r,t,ht,htr,hr,hp,hu,hw,hlog⟩ := pair_params hg hg' hb rfl hab hbc hz
  obtain ⟨_,_,hy,_⟩ := power_to_bernoulli hg hg' ht rfl htr hp rfl
  have bl := hr0 u
  have hlaw : radiusLaw u = r := by
    unfold radiusLaw UniformPower.hi lo amp phase
    rw [eg,eb,←ha0,←hc0,hr]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [hlaw] at bl
  have hr1 : (r:ℝ) ∈ Set.Icc d R := ⟨((min_le_right ..).trans (min_le_left ..)).trans bl.1,bl.2⟩
  obtain ⟨G,hG,heG,hfG,hgap⟩ :=
    soft_shift hg hg' hb rfl hc hi F hf hγ he ha ht htr hr hp hu hw hlog (hs _ _ F) rfl
  have hgl := lower_cap G hd0 hg1 hp1 hr1 hk hk' hγ heG hfG hy
  have hdg : 0 ≤ deviation γ G := sum_nonneg fun _ _ => sq_nonneg _
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hx : deviation γ F ≤ k⁻¹*(Fintype.card ι*(powerLaw μ γ b-powerCapacity μ F)) := by
    rw [le_inv_mul_iff₀ hkp]
    have hs' := (iid_capacity hg hg' hb hc hi F hγ he).2
    rw [←le_sub_iff_add_le',div_le_iff₀ hn] at hs'
    rw [mul_comm (Fintype.card ι:ℝ)]
    exact (mul_le_mul_of_nonneg_right hscale (sum_nonneg fun _ _ => sq_nonneg _)).trans hs'
  rw [subframeLoss,hG] at hgl
  rw [subframeLoss]
  unfold capGap at hgl hgap
  linarith only [hx,hgl,hdg,mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ K*Fintype.card ι by positivity)]

end ManovaMoments.UniformPower
