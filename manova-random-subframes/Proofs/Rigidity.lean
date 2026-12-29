module

public import Proofs.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e : ℝ}

theorem rigidity [Nonempty ι] [Nonempty κ] (F : Matrix κ ι ℂ)
    (hp : 0 < p) (hq : p < 1) (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι)
    (hb : Benchmark γ p ρ e) :
    deviation γ F ≤ rigidConstant γ p ρ e * Fintype.card ι *
      (erasure p (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)) := by
  let B := ((Real.sqrt ρ:ℝ):ℂ) • F
  let n : ℝ := Fintype.card ι
  let y := cross p B B / n
  let k := cost p y
  let t := 1-p*y/γ
  let b := base γ p ρ y
  have hn : 0 < n := by unfold n;exact_mod_cast Fintype.card_pos
  have hy : y ≤ e := by
    have hh := mmse _ hp hq hg hr hγ (scaled_energy F _ hr.le he) hb
    rw [erasure_eq _ hp] at hh
    exact (sub_le_sub_iff_left _).mp hh
  have hy1 := hy.trans_lt hb.2.1
  have hy' : 0 ≤ y := div_nonneg (cross_pos ⟨hp.le,hq.le⟩ _) hn.le
  have hk : 0 < k := cost_pos hp hq hy1
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hg).mpr
    ((mul_le_mul_of_nonneg_left hy hp.le).trans_lt hb.2.2.1))
  have hc : cross p B B = y*n := (div_mul_cancel₀ _ hn.ne').symm
  have hb' : 0 < b := (base_pos hg hr hb).trans_le (base_mono hg hp hr hy)
  have he' : b*γ=t*ρ := div_mul_cancel₀ _ hg.ne'
  have hu : rt (T p B) = t*Fintype.card κ := by
    have hs := self_trace B p
    rw [hc,hγ] at hs
    rw [hγ]
    unfold t
    rw [sub_mul,one_mul,←mul_assoc (p*y/γ),div_mul_cancel₀ _ hg.ne']
    change p*(y*n) = γ*n - _ at hs
    change _ = γ*n - _*n
    linarith
  have ha : 0 ≤ k*(1-t) := by
    unfold t;rw [sub_sub_cancel];exact mul_nonneg hk.le (by positivity)
  have hu' : 0 ≤ (b-k*(1-t))*γ ∧ (b-k*(1-t))*γ ≤ gapSlope γ p ρ e*(e-y) :=
    gap_slope hg hp hq hr hb hy
  have hab := sub_nonneg.mp (nonneg_of_mul_nonneg_left hu'.1 hg)
  let d (i : κ) := ρ*lambdas F i
  have hd : ∀ i, 0 ≤ d i := fun i =>
    mul_nonneg hr.le ((posSemidef_self_mul_conjTranspose F).eigenvalues_nonneg i)
  have hs : t*(∑ i, d i) = b*Fintype.card κ := by
    unfold d
    rw [←Finset.mul_sum,spectrum_sum,he,hγ,←mul_assoc b,he',mul_assoc]
  obtain ⟨U,hU,hU'⟩ := spectrum_energy F hr
  have h := aggregate hp hq B U hU d hU' hd y hy1 hc (rfl : k=_) hk hu ht hs hb' ha hab
  rw [←scale_deviation F hb' he',hγ,←mul_assoc (b-k*(1-t))] at h
  have h0 := base_pos hg hr hb
  have h1 := sub_pos.mpr hb.2.1
  have hq' := sub_pos.mpr hq
  have hh : 0 ≤ 6+8*(1/(p*(1-e)))/base γ p ρ e := by positivity
  have h2 := mul_le_mul (constant_bound hg hp hr hb hy hy')
    (mul_le_mul_of_nonneg_right hu'.2 hn.le) (mul_nonneg hu'.1 hn.le) hh
  have h3 := mul_le_mul_of_nonneg_right (base_mono hg hp hr hy)
    (show 0 ≤ deviation γ F by exact sum_nonneg fun _ _ => sq_nonneg _)
  rw [erasure_eq _ hp,sub_sub_sub_cancel_left]
  apply le_of_mul_le_mul_left _ h0
  apply (h3.trans (h.trans h2)).trans_eq
  change _ = base γ p ρ e*(rigidConstant γ p ρ e*n*(e-y))
  unfold rigidConstant
  field_simp

end ManovaMoments
