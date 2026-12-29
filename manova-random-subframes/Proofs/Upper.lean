module

public import Proofs.UpperFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u p γ ρ e : ℝ}

theorem projection_upper [Nonempty ι] (h : Projection P) (hs : Strand p u e)
    (ht : rt P = flux p u e * Fintype.card ι) :
    Fintype.card ι * (erasure p (projScale P u) - (1-u*load u e)) ≤
      u^2 * blowup p u * (diagCost P (flux p u e)+offFourth P) := by
  have hd : Density p := ⟨hs.hp.le,hs.hq.le⟩
  have hu := hs.hu.le
  have hh := h.fluct_lower hu hd hs.he.le
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  have hp := hs.hp
  have he := hs.he
  have hv := sub_pos.mpr hs.hq
  rw [h.balance hu p,flux,volume] at ht
  rw [erasure_eq _ hp,h.proj_cross hu,sub_sub_sub_cancel_left,mul_sub,mul_div_cancel₀ _ hn.ne']
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.transport hs) (sq_nonneg u)).trans_eq (mul_assoc _ _ _).symm)
  by_cases hc : Fintype.card ι*load u e ≤ activeSum P p u
  · have hg := mul_le_mul_of_nonneg_left hc hu
    exact (show (Fintype.card ι:ℝ)*(u*load u e)-u*activeSum P p u ≤ 0 by linarith).trans
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => E_pos hd fun _ => sq_nonneg _))
  have hk : 1-p ≤ (1-p)*(1+u*e)^2+p*(1+u) := by
    have hu' : 1 ≤ (1+u*e)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    nlinarith
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hv.le hu),
    congrArg (fun z => z*u) ht,mul_le_mul_of_nonneg_right hk
      (mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge hc)))]

theorem strand_ready (hg : 0 < γ) (hg' : γ < 1) (hr : 0 < ρ)
    (hp : 0 < p) (hq : p < 1) (hb : Benchmark γ p ρ e) :
    Strand p (ρ/γ) (steady γ ρ e) := by
  have h := steady_pos hg hr hb
  have hu := div_pos hr hg
  have he := steady_flux hg hr hb
  rw [flux,volume,load] at he
  refine ⟨hp,hq,hu,h.lt_of_ne (by intro ht;rw [←ht] at he;simp at he;linarith),?_⟩
  by_contra! hh
  have hj : 1 ≤ (1+ρ/γ)*(steady γ ρ e/(1+ρ/γ*steady γ ρ e)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)];linarith
  linarith [mul_le_mul_of_nonneg_left hj hp.le,mul_le_mul_of_nonneg_left hh (sub_pos.mpr hq).le]

def upperRate (γ p ρ : ℝ) :=
  2*ρ/γ^2*blowup p (ρ/γ) + (2/p+2/(1-p))/γ

theorem upper_compare [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hg' : γ < 1) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (Z : Matrix κ ι ℂ) (hz : Z*Zᴴ=1) (D : ℝ)
    (hd : diagCost (Zᴴ*Z) γ+offFourth (Zᴴ*Z) ≤ D)
    (hc : sqm (((Real.sqrt ρ:ℝ):ℂ) • F - ((Real.sqrt (ρ/γ):ℝ):ℂ) • Z) ≤ ρ/γ*D)
    (hb : Benchmark γ p ρ e) :
    Fintype.card ι * (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) ≤
      ρ*upperRate γ p ρ*D := by
  let B := ((Real.sqrt ρ:ℝ):ℂ) • F
  let C := ((Real.sqrt (ρ/γ):ℝ):ℂ) • Z
  have hs : Projection (Zᴴ*Z) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_conjTranspose]
    rw [←Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Z,hz,Matrix.mul_one]
  have ht : rt (Zᴴ*Z) = γ*Fintype.card ι := by
    rw [rt,trace_mul_comm,hz,←rt,rt_one,hγ]
  have hu := div_pos hr hg
  have hf : sqm C = ρ*Fintype.card ι := by
    unfold sqm C
    rw [scaled_gram _ hu.le,rt_smul,ht,←mul_assoc,div_mul_cancel₀ _ hg.ne']
  have hb' : sqm B = ρ*Fintype.card ι := scaled_energy F _ hr.le he
  have hk := transfer C B hp hq hg hr hγ hf hb' hb
  have hj := projection_upper hs (strand_ready hg hg' hr hp hq hb) (by rwa [steady_flux hg hr hb])
  rw [←polar_erasure Z hz hu.le,steady_flux hg hr hb,steady_load hg hr hb,show ρ/γ*(e*γ/ρ)=e by field_simp] at hj
  change sqm (B-C) ≤ _ at hc
  let d := diagCost (Zᴴ*Z) γ + offFourth (Zᴴ*Z)
  have := sub_pos.mpr hq
  have hm : 0 ≤ blowup p (ρ/γ) := by unfold blowup;positivity
  refine hk.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2/p+2/(1-p)))).trans ?_
  change 2*((ρ/γ)^2*blowup p (ρ/γ)*d)+_ ≤ _
  rw [upperRate,mul_add ρ,add_mul (ρ*_) (ρ*_)]
  apply add_le_add
  · refine (le_of_eq ?_ : _ ≤ ρ*(2*ρ/γ^2*blowup p (ρ/γ))*d).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
    ring
  exact le_of_eq (by ring)

theorem upper [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hg' : γ < 1) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    Fintype.card ι * (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) ≤
      ρ*upperRate γ p ρ*subframeLoss γ F := by
  obtain ⟨Z,hz,he',hc⟩ := polar F h hg hr
  have hd : 0 ≤ deviation γ F := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ diagCost (rowProjection F) γ + offFourth (rowProjection F) :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _)
  apply upper_compare F hp hq hg hg' hr hγ he Z hz _ _ _ hb
  · rw [he'];exact le_add_of_nonneg_left hd
  rw [←neg_sub,sqm,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,←sqm,hc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) (by positivity)

end ManovaMoments
