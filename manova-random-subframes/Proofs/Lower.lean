module

public import Proofs.Numerals
public import Proofs.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ ρ p e : ℝ}

attribute [local instance] twoAtLeastTwo in
def stabilityCost (γ p ρ e : ℝ) :=
  rigidConstant γ p ρ e + tightCost γ p ρ e*(2+(2/p+2/(1-p))*(ρ/γ)*rigidConstant γ p ρ e)

def subframeLoss (γ : ℝ) (F : Matrix κ ι ℂ) :=
  deviation γ F + (diagCost (rowProjection F) γ + offFourth (rowProjection F))

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem scaled_gram (Z : Matrix κ ι ℂ) {u : ℝ} (hu : 0 ≤ u) :
    (((Real.sqrt u:ℝ):ℂ) • Z)ᴴ * (((Real.sqrt u:ℝ):ℂ) • Z) = (u:ℂ) • (Zᴴ*Z) := by
  have he : ((Real.sqrt u:ℝ):ℂ)*((Real.sqrt u:ℝ):ℂ) = u := by exact_mod_cast Real.mul_self_sqrt hu
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

theorem polar_erasure (Z : Matrix κ ι ℂ) (hz : Z*Zᴴ=1) {u : ℝ} (hu : 0 ≤ u) :
    erasure p (((Real.sqrt u:ℝ):ℂ) • Z) = erasure p (projScale (Zᴴ*Z) u) := by
  have he : (Zᴴ*Z)ᴴ*(Zᴴ*Z) = Zᴴ*Z := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Z,hz,Matrix.mul_one]
  have hnorm (b : Bits ι) :
      normal ((((Real.sqrt u:ℝ):ℂ) • Z) * mask 0 b) =
      normal (projScale (Zᴴ*Z) u * mask 0 b) := by
    rw [normal,normal,projScale,conjTranspose_mul,conjTranspose_mul ( _ • _),←Matrix.mul_assoc,
      ←Matrix.mul_assoc ((mask 0 b)ᴴ * _),Matrix.mul_assoc _ _ (((Real.sqrt u:ℝ):ℂ) • Z),
      Matrix.mul_assoc _ _ (((Real.sqrt u:ℝ):ℂ) • (Zᴴ*Z)),scaled_gram _ hu,scaled_gram _ hu,he]
  simp only [erasure,hnorm]

theorem transfer [Nonempty ι] [Nonempty κ] (B C : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : sqm B = ρ * Fintype.card ι)
    (hf : sqm C = ρ * Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    Fintype.card ι * (erasure p C - (1-e)) ≤
      2 * (Fintype.card ι * (erasure p B - (1-e))) + (2/p+2/(1-p))*sqm (C-B) := by
  let H := C-B
  have hh : B+H = C := by unfold H; abel
  have hu := erasure_reflect B H hp hq
  have hs := sqm_reflect B H
  rw [hh] at hu hs
  have hv := erasure_relax (B-H) hp hq hg hr hγ (2*sqm H) (by linarith [sqm_nonneg H]) (by linarith) hb
  have hm := sub_pos.mpr hq
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  have he' : (Fintype.card ι:ℝ)*(2*sqm H/(Fintype.card ι*p)) = 2/p * sqm H := by field_simp
  have hf' : (Fintype.card ι:ℝ)*(2*sqm H/((1-p)*Fintype.card ι)) = 2/(1-p) * sqm H := by field_simp
  change _ ≤ _ + (2/p+2/(1-p))*sqm H
  linarith only [mul_le_mul_of_nonneg_left hu hn.le,mul_le_mul_of_nonneg_left hv hn.le,he',hf']

theorem stability [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) :
    subframeLoss γ F ≤ stabilityCost γ p ρ e * Fintype.card ι *
      (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) := by
  obtain ⟨Z,hz,he',hc⟩ := polar F h hg hr
  let B := ((Real.sqrt ρ:ℝ):ℂ) • F
  let C := ((Real.sqrt (ρ/γ):ℝ):ℂ) • Z
  let w := Fintype.card ι * (erasure p B - (1-e))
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
  have hk := transfer B C hp hq hg hr hγ hb' hf hb
  have hj := steady_lower hs hg hr hp hq hb ht
  rw [←polar_erasure Z hz hu.le,he',mul_assoc] at hj
  change sqm (C-B) = _ at hc
  rw [hc] at hk
  have hu' : 0 ≤ tightCost γ p ρ e := projBudget_nonneg hu hp hq
  have hm := sub_pos.mpr hq
  have hv : deviation γ F ≤ rigidConstant γ p ρ e * w := by
    rw [show w = Fintype.card ι * (erasure p B - (1-e)) by rfl,←mul_assoc]
    exact rigidity F hp hq hg hr hγ he hb
  have hv' : Fintype.card ι * (erasure p C - (1-e)) ≤
      (2+(2/p+2/(1-p))*(ρ/γ)*rigidConstant γ p ρ e)*w := by
    refine hk.trans ?_
    change 2*w+_ ≤ _
    rw [add_mul (2:ℝ), mul_assoc (2/p+2/(1-p)),mul_assoc (2/p+2/(1-p)),mul_assoc (ρ/γ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hu.le) (by positivity))
  have hw := add_le_add hv (hj.trans (mul_le_mul_of_nonneg_left hv' hu'))
  rw [←mul_assoc (tightCost _ _ _ _),←add_mul] at hw
  rw [mul_assoc]
  exact hw

end ManovaMoments
