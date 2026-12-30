module

public import Proofs.OptimalReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Nonempty ι] [Nonempty κ] {γ p e ρ δ R K : ℝ}

/-- The order obstruction for the error requires only the energy constraint.
In the rank-deficient case a single missing singular value suffices. -/
theorem error_floor (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hg' : γ ≤ 1) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) (hb : Benchmark γ p ρ e) :
    (γ*(1-γ))^2 ≤ stabilityCost γ p ρ e * (Fintype.card ι * mmseGap p ρ e F) := by
  rw [←mul_assoc]
  by_cases h : PosDef (F*Fᴴ)
  · exact (frame_floor F hg hg' hγ).trans (stability F hp hq hg hr hγ he h hb)
  have hn : ¬ ∀ i, 0 < lambdas F i := fun hv =>
    h ((posSemidef_self_mul_conjTranspose F).isHermitian.posDef_iff_eigenvalues_pos.mpr hv)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hz : lambdas F i = 0 := le_antisymm (le_of_not_gt hi)
    ((posSemidef_self_mul_conjTranspose F).eigenvalues_nonneg i)
  have hf : (γ*(1-γ))^2 ≤ deviation γ F := by
    refine le_trans ?_ (single_le_sum (f:=fun i => (Real.sqrt (γ*lambdas F i)-1)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    rw [hz,mul_zero,Real.sqrt_zero,zero_sub,neg_sq,one_pow]
    exact pow_le_one₀ (mul_nonneg hg.le (sub_nonneg.mpr hg')) (by nlinarith)
  have ha : 0 ≤ mmseGap p ρ e F := sub_nonneg.mpr (mmse _ hp hq hg hr hγ
    (scaled_energy F _ hr.le he) hb)
  have hu : 0 ≤ tightCost γ p ρ e := projBudget_nonneg (div_pos hr hg) hp hq
  have ht := base_pos hg hr hb
  have hm := sub_pos.mpr hq
  have hu' := sub_pos.mpr hb.2.1
  refine (hf.trans (rigidity F hp hq hg hr hγ he hb)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) ha
  unfold stabilityCost rigidConstant gapSlope
  exact le_add_of_nonneg_right (by positivity)

/-- A common lower bound for both gaps, uniform in dimension on compact parameter boxes. -/
theorem energy_low (F : Matrix κ ι ℂ)
    (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ)) (hp : p ∈ Set.Icc δ (1-δ))
    (hr : ρ ∈ Set.Icc δ R) (hk : 0 < K) (hl : LowerControl δ R K)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) (hb : Benchmark γ p ρ e) :
    δ^4/(2*K) ≤ Fintype.card ι*mmseGap p ρ e F ∧
    δ^4/(2*K) ≤ Fintype.card ι*capGap γ p ρ e F := by
  have hp0 := hd.trans_le hp.1
  have hg0 := hd.trans_le hg.1
  have hr0 := hd.trans_le hr.1
  have hq := hp.2.trans_lt (show 1-δ < 1 by linarith)
  have hh : δ^4 ≤ (γ*(1-γ))^2 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq δ]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hg.1 (by linarith [hg.2]) hd.le hg0.le) 2
  have bound (r y : ℝ) (hu : r ∈ Set.Icc (δ/2) R) (hy : Benchmark γ p r y) :
      δ^4 ≤ K*(Fintype.card ι*mmseGap p r y F) := by
    have hu' := (half_pos hd).trans_le hu.1
    have ha : 0 ≤ mmseGap p r y F := sub_nonneg.mpr (mmse _ hp0 hq hg0 hu' hγ
      (scaled_energy F _ hu'.le he) hy)
    exact (hh.trans (error_floor F hp0 hq hg0 (by linarith [hg.2]) hu' hγ he hy)).trans
      (mul_le_mul_of_nonneg_right (hl γ p r y hg hp hu hy) (by positivity))
  rw [div_le_iff₀' (by positivity),div_le_iff₀' (by positivity)]
  constructor
  · linarith only [bound ρ e ⟨by linarith [hr.1],hr.2⟩ hb,pow_nonneg hd.le 4]
  obtain ⟨x,hx,_⟩ := benchmark_exists hg0 hp0 hq (half_pos hr0)
  obtain ⟨r,y,hr1,hr2,hy,hid⟩ := ratio F hp0 hq hg0 hr0 (half_lt_self hr0) hb hx
  have hu := (half_pos hr0).trans hr1
  have hc : 0 ≤ capGap γ p ρ e F :=
    sub_nonneg.mpr (log_capacity F hp0 hq hg0 hγ he hb)
  have hc' : 0 ≤ capGap γ p (ρ/2) x F :=
    sub_nonneg.mpr (log_capacity F hp0 hq hg0 hγ he hx)
  have hz : mmseGap p r y F ≤ 2*capGap γ p ρ e F := by
    apply le_of_mul_le_mul_left _ hr0
    linarith only [hid,mul_nonneg hc' hu.le,mul_le_mul_of_nonneg_left hr2.le hc]
  refine (bound r y ⟨by linarith [hr.1],hr2.le.trans hr.2⟩ hy).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ (Fintype.card ι:ℝ))) hk.le).trans_eq ?_
  ring

end ManovaMoments
