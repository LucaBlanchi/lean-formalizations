module

public import Proofs.TailDecay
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

theorem iid_unbounded (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      powerLaw μ γ b-powerCapacity μ F ≤ K * (subframeLoss γ F/Fintype.card ι) + ε := by
  let h := γ/(γ+b)
  obtain ⟨hl,hh,_,hhb⟩ := root_parameters hg hg' hb rfl
  obtain ⟨r,hr,hbr,hc',hi',ht⟩ := tail_threshold hl hh hhb hi (half_pos hε)
  let p := b*tilt h b r/r
  have hp : p=b*tilt h b r/r := rfl
  obtain ⟨hp0,hp1,hy,_⟩ := power_to_bernoulli hg hg' hb rfl hbr hp rfl
  obtain ⟨δ,hd,hgδ,hpδ,hrδ⟩ := interior_box hg hg' hp0 hp1 (show (0:ℝ) < r from hb.trans hbr)
  obtain ⟨C,_,hc0,_,hu,_⟩ := controls hd r
  have hpr : (0:ℝ) < r := hb.trans hbr
  refine ⟨p*(r*C),by positivity,?_⟩
  intro ι κ _ _ _ _ _ _ F hf hγ he
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hq := tail_reduction hl hh hb hhb hc hi F he hr hp ⟨hp0.le,hp1.le⟩ hc' hi'
  have hg1 := power_gap_mean hg hg' hb rfl hc hi F
  have hg2 := upper_cap F hd hgδ hpδ hrδ hc0 hu hγ he hf hy
  have hg3 := bernoulli_representation hg hg' hb rfl hbr hp rfl F
  unfold capGap at hg2
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_left_comm,mul_div_cancel₀ _ hn.ne']
  linarith only [hq,hg1,hg3,mul_le_mul_of_nonneg_left hg2 hp0.le,
    mul_lt_mul_of_pos_left ht hn]

end ManovaMoments
