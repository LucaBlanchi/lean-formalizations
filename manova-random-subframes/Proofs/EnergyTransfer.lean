module

public import Proofs.Reflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {p γ ρ e : ℝ} [Nonempty ι] [Nonempty κ]

theorem erasure_relax (B : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1)
    (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (d : ℝ) (hd : 0 ≤ d)
    (he : sqm B = ρ * Fintype.card ι + d)
    (hb : Benchmark γ p ρ e) :
    (1-e) - d / ((1-p)*Fintype.card ι) ≤ erasure p B := by
  let n : ℝ := Fintype.card ι
  let y := cross p B B / n
  have hn : 0 < n := by unfold n;positivity
  have hq' := sub_pos.mpr hq
  have h1 : y < 1 := (div_lt_iff₀ hn).mpr
    (by rw [one_mul]; exact cross_lt ⟨hp.le,hq.le⟩ B)
  have hy : 0 ≤ y := div_nonneg (cross_pos ⟨hp.le,hq.le⟩ _) hn.le
  rw [erasure_eq _ hp]
  change 1-e-d/((1-p)*n) ≤ 1-y
  suffices hh : y-e ≤ d/((1-p)*n) by linarith
  by_cases h : y ≤ e
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have hd' : rt (Bᴴ * B) = (ρ+d/n)*n := by rw [add_mul,div_mul_cancel₀ _ hn.ne'];exact he
  have hu : y*(1-p*y) ≤ (ρ+d/n)*(1-p*y/γ)*(1-y) := dual_estimate B hp hq hγ hd'
  have he' := sub_pos.mpr hb.2.1
  have hh : (1-p*y/γ)*(1-y)*(1-e) ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity : 0 ≤ p*y/γ)) (sub_pos.mpr h1).le)
      he'.le).trans (by rw [one_mul]; exact (mul_le_of_le_one_left he'.le (sub_le_self 1 hy)).trans (sub_le_self _ hb.1))
  have hg' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show ρ*(1-p*y/γ) ≤ ρ*(1-p*e/γ) by gcongr; exact le_of_not_ge h)
      he'.le) (sub_pos.mpr h1).le
  have hv : (y-e)*(1-p) ≤ d/n := by
    linarith only [mul_le_mul_of_nonneg_right hu he'.le,
      congrArg (fun z => z*(1-y)) hb.2.2.2,hg',
      mul_le_mul_of_nonneg_left hh (div_nonneg hd hn.le),
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hp.le) he'.le)
      (sub_pos.mpr h1).le]
  rw [mul_comm (1-p),←div_div, le_div_iff₀ hq']
  exact hv

omit [Nonempty κ] in
theorem erasure_reflect (B H : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1) :
    erasure p (B+H) + erasure p (B-H) ≤ 2*erasure p B + 2*sqm H/(Fintype.card ι*p) := by
  have he := E_mono (p:=p) ⟨hp.le,hq.le⟩ (trace_reflection B H)
  rw [E_add,E_add,E_mul,E_const] at he
  unfold erasure
  rw [←add_div,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [trace_selected,E_sub,E_const]
  linarith

end ManovaMoments
