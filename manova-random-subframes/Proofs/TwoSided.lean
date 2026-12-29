module

public import Proofs.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Nonempty ι] [Nonempty κ] {γ p e ρ δ R C K : ℝ}

theorem lower_cap (F : Matrix κ ι ℂ)
    (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ)) (hp : p ∈ Set.Icc δ (1-δ))
    (hr : ρ ∈ Set.Icc δ R) (hk : 0 < K) (hl : LowerControl δ R K)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    subframeLoss γ F ≤ 2*K * (Fintype.card ι*capGap γ p ρ e F) := by
  have hp0 := hd.trans_le hp.1
  have hg0 := hd.trans_le hg.1
  have hr0 := hd.trans_le hr.1
  have hq := hp.2.trans_lt (show 1-δ < 1 by linarith)
  obtain ⟨x,hx,_⟩ := benchmark_exists hg0 hp0 hq (half_pos hr0)
  obtain ⟨r,y,hr1,hr2,hy,hid⟩ := ratio F hp0 hq hg0 hr0 (half_lt_self hr0) hb hx
  have hu := (half_pos hr0).trans hr1
  have ht := stability F hp0 hq hg0 hu hγ he h hy
  rw [mul_assoc] at ht
  have ha : 0 ≤ mmseGap p r y F := sub_nonneg.mpr (mmse _ hp0 hq hg0 hu hγ
    (scaled_energy F _ hu.le he) hy)
  have hc : 0 ≤ capGap γ p ρ e F :=
    sub_nonneg.mpr (log_capacity F hp0 hq hg0 hγ he hb)
  have hc' : 0 ≤ capGap γ p (ρ/2) x F :=
    sub_nonneg.mpr (log_capacity F hp0 hq hg0 hγ he hx)
  have hy' := hl γ p r y hg hp ⟨by linarith [hr.1],hr2.le.trans hr.2⟩ hy
  have hz : mmseGap p r y F ≤ 2*capGap γ p ρ e F := by
    apply le_of_mul_le_mul_left _ hr0
    linarith only [hid,mul_nonneg hc' hu.le,mul_le_mul_of_nonneg_left hr2.le hc]
  refine ht.trans ?_
  refine (mul_le_mul hy' (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (Fintype.card ι:ℝ)))
    (by positivity) hk.le).trans_eq ?_
  ring

theorem upper_cap (F : Matrix κ ι ℂ)
    (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ)) (hp : p ∈ Set.Icc δ (1-δ))
    (hr : ρ ∈ Set.Icc δ R) (hc : 0 < C) (hl : UpperControl δ R C)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    Fintype.card ι * capGap γ p ρ e F ≤ R*C * subframeLoss γ F := by
  have hp0 := hd.trans_le hp.1
  have hg0 := hd.trans_le hg.1
  have hr0 := hd.trans_le hr.1
  have hq := hp.2.trans_lt (show 1-δ < 1 by linarith)
  have hx : Benchmark γ p 0 0 := by simp [Benchmark,hg0]
  obtain ⟨r,y,hr1,hr2,hy,hid⟩ := ratio F hp0 hq hg0 hr0 hr0 hb hx
  have ht := upper F hp0 hq hg0 (hg.2.trans_lt (by linarith)) hr1 hγ he h hy
  have hz : capGap γ p 0 0 F = 0 := by simp [capGap,logLaw,capacity_zero]
  rw [hz,sub_zero,sub_zero] at hid
  have hD : 0 ≤ subframeLoss γ F := add_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))
  have hy' := hl γ p r hg hp ⟨hr1.le,hr2.le.trans hr.2⟩
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hr1.le) hD
  have hd' : Fintype.card ι * mmseGap p r y F ≤ r * C * subframeLoss γ F := ht.trans ha
  apply le_of_mul_le_mul_right _ hr1
  linarith only [congrArg (fun z => (Fintype.card ι:ℝ)*z) hid,mul_le_mul_of_nonneg_left hd' hr0.le,
    mul_le_mul_of_nonneg_right hr.2 (by positivity : 0 ≤ r*C*subframeLoss γ F)]

theorem rigid_gap (F : Matrix κ ι ℂ)
    (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ)) (hp : p ∈ Set.Icc δ (1-δ))
    (hr : ρ ∈ Set.Icc δ R) (hc : 0 < C) (hk : 0 < K)
    (hl : LowerControl δ R K) (hu : UpperControl δ R C)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    subframeLoss γ F ≤ 2*K * (Fintype.card ι*mmseGap p ρ e F) ∧
    Fintype.card ι * mmseGap p ρ e F ≤ R*C * subframeLoss γ F := by
  have hp0 := hd.trans_le hp.1
  have hg0 := hd.trans_le hg.1
  have hr0 := hd.trans_le hr.1
  have hq := hp.2.trans_lt (show 1-δ < 1 by linarith)
  have hD : 0 ≤ subframeLoss γ F := add_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))
  constructor
  · have ht := stability F hp0 hq hg0 hr0 hγ he h hb
    rw [mul_assoc] at ht
    have ha : 0 ≤ mmseGap p ρ e F := sub_nonneg.mpr (mmse _ hp0 hq hg0 hr0 hγ
      (scaled_energy F _ hr0.le he) hb)
    have hy := hl γ p ρ e hg hp ⟨by linarith [hr.1],hr.2⟩ hb
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith : stabilityCost γ p ρ e ≤ 2*K)
      (by positivity : 0 ≤ Fintype.card ι*mmseGap p ρ e F))
  have ht := upper F hp0 hq hg0 (hg.2.trans_lt (by linarith)) hr0 hγ he h hb
  have hy := hu γ p ρ hg hp ⟨hr0.le,hr.2⟩
  exact ht.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hy hr0.le).trans
    (mul_le_mul_of_nonneg_right hr.2 hc.le)) hD)

end ManovaMoments
