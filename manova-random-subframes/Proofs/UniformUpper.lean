module
public import Proofs.UniformTail
public import Proofs.UniformLower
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

theorem probability_box (R : ℝ≥0) (hR : 1 ≤ R) (hbig : ∀ u : Point μ δ, root u < R) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d ≤ (R:ℝ) ∧ ∀ u : Point μ δ,
      (root u:ℝ)*tilt (phase u) (root u) R/R ∈ Set.Icc d (1-d) := by
  let _ := graph_compact μ hd
  let p (u : Point μ δ) := (root u:ℝ)*tilt (phase u) (root u) R/R
  have hc : Continuous p := by
    have hr := root_real hd hm
    exact (hr.mul (continuous_const.add ((phase_cont hd hm).mul
      (continuous_const.sub hr)))).div_const _
  have hx (u : Point μ δ) : 0 < p u ∧ p u < 1 := by
    obtain ⟨hg,hg',_⟩ := parameters hd hm u
    obtain ⟨h1,h2,_⟩ := power_to_bernoulli hg hg' (root_pos hd hm u) rfl (hbig u) rfl rfl
    exact ⟨h1,h2⟩
  obtain ⟨a,_,ha,_,hp⟩ := bounded_pos hc fun u => (hx u).1
  obtain ⟨c,_,hb,_,hq⟩ := bounded_pos (continuous_const.sub hc) fun u => sub_pos.mpr (hx u).2
  let d := min (min δ 1) (min a c)
  have he : 0 < d := lt_min (lt_min hd zero_lt_one) (lt_min ha hb)
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ : (d ≤ δ ∧ d ≤ 1) ∧ d ≤ a ∧ d ≤ c := by
    rw [←le_min_iff,←le_min_iff,←le_min_iff]
  refine ⟨d,he,h1,h2.trans hR,fun u => ⟨h3.trans (hp u).1,?_⟩⟩
  exact le_sub_comm.mp (h4.trans (hq u).1)

theorem upper (hint : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (ε : ℝ) (hε : 0 ≤ ε) (ok : 0 < ε ∨ ∃ A, ∀ᵐ x ∂μ, x ≤ A) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ : ℝ) (b : ℝ≥0), γ ∈ Set.Icc δ (1-δ) → 0 < b →
      (∫ t, centred (γ/(γ+b)) b t ∂μ = 0) →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ),
      PosDef (F*Fᴴ) → (Fintype.card κ:ℝ) = γ*Fintype.card ι → rt (Fᴴ * F) = Fintype.card ι →
      powerLaw μ γ b-powerCapacity μ F ≤ K * (subframeLoss γ F/Fintype.card ι) + ε := by
  obtain ⟨r,hr,hbr,ht⟩ : ∃ R : ℝ≥0, 1 ≤ R ∧ (∀ u : Point μ δ, root u < R) ∧
      ∀ u : Point μ δ, (∫ x, tailLoss (phase u) (root u) R x ∂μ) ≤ ε/2 := by
    rcases ok with hp|⟨A,hA⟩
    · exact tail_box hd hm hint (half_pos hp)
    obtain ⟨R,hR,ha,hb⟩ := common_limit hd hm A
    refine ⟨R,hR,hb,fun u => ?_⟩
    obtain ⟨hl,_,_,hp⟩ := phase_parameters hd hm u
    have hzero : (tailLoss (phase u) (root u) R) =ᵐ[μ] (fun _ => 0) :=
      hA.mono fun _ hx => tail_low hl hp (zero_lt_one.trans_le hR) (hx.trans ha)
    rw [integral_congr_ae hzero,integral_zero];positivity
  obtain ⟨d,hd0,hd1,hr0,hp0⟩ := probability_box hd hm r hr hbr
  obtain ⟨C,_,hc0,_,hu,_⟩ := controls hd0 r
  have hpr : (0:ℝ) < r := zero_lt_one.trans_le hr
  refine ⟨r*C,by positivity,?_⟩
  intro γ b hgδ hb hc ι κ _ _ _ _ _ _ F hf hγ he
  have hg := hd.trans_le hgδ.1
  have hg' := hgδ.2.trans_lt (by linarith : 1-δ < 1)
  obtain ⟨u,eg,eb⟩ := locate hd hgδ hb hc
  have hpg := hp0 u
  have hb' := hbr u
  have ht' := ht u
  unfold phase at hpg ht'
  rw [eg,eb] at hpg ht'
  rw [eb] at hb'
  obtain ⟨hl,hh,_,hhb⟩ := root_parameters hg hg' hb rfl
  let h := γ/(γ+b)
  let p := b*tilt h b r/r
  have hp : p=b*tilt h b r/r := rfl
  obtain ⟨hpos,hlt,hy,_⟩ := power_to_bernoulli hg hg' hb rfl hb' hp rfl
  have hc' := tail_cont hr hl hhb
  have hi' : Integrable (tailLoss h b r) μ :=
    (hint.add (integrable_const ((1/h)/h))).mono' hc'.aestronglyMeasurable
      (Eventually.of_forall (tail_loss_bound hl hh hhb hr hb'))
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hq := tail_reduction hl hh hb hhb hc hint F he hr hp ⟨hpos.le,hlt.le⟩ hc' hi'
  have hg1 := power_gap_mean hg hg' hb rfl hc hint F
  change p ∈ Set.Icc d (1-d) at hpg
  have hg2 := upper_cap F hd0 ⟨hd1.trans hgδ.1,hgδ.2.trans (sub_le_sub_left hd1 _)⟩
    hpg ⟨hr0,le_rfl⟩ hc0 hu hγ he hf hy
  have hg3 := bernoulli_representation hg hg' hb rfl hb' hp rfl F
  have hD : 0 ≤ subframeLoss γ F := add_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))
  have hg4 := (mul_le_mul_of_nonneg_left hg2 hpos.le).trans (mul_le_of_le_one_left
    (show 0 ≤ (r:ℝ)*C*subframeLoss γ F by positivity) hlt.le)
  unfold capGap at hg4
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_left_comm,mul_div_cancel₀ _ hn.ne']
  linarith only [hq,hg1,hg3,hg4,mul_le_mul_of_nonneg_left ht' hn.le]

end ManovaMoments.UniformPower
