module

public import Proofs.Mmse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e : ℝ}

theorem size_mean (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) :
    E p (fun b : Bits ι => rt (mask 0 b)) = Fintype.card ι * p := by
  have he (i : ι) : E p (fun b => (bit 0 (b i)).re) = p := by
    simpa [E_const] using E_active p (fun _ => 1) i
  simp [rt,trace,mask,Complex.re_sum,E_sum,he]

omit [Fintype κ] [DecidableEq κ] in
theorem ridge_product (B : Matrix κ ι ℂ) (b : Bits ι) :
    (B*mask 0 b) * (B*mask 0 b)ᴴ = B * mask 0 b * Bᴴ := by
  rw [conjTranspose_mul,mask_star,←Matrix.mul_assoc,Matrix.mul_assoc B,mask_idem]

theorem trace_selected (B : Matrix κ ι ℂ) (b : Bits ι) :
    rt (mask 0 b * (normal (B*mask 0 b))⁻¹) = rt (mask 0 b) - (Fintype.card κ - rt (W B b)) := by
  let X := B * mask 0 b
  have he : ((1:Mat κ)+X*Xᴴ)⁻¹ = W B b := by unfold X W ridge; rw [ridge_product]
  have hx : mask 0 b * Xᴴ = Xᴴ := by
    unfold X
    rw [conjTranspose_mul,mask_star,←Matrix.mul_assoc,mask_idem]
  have h : X*Xᴴ*W B b = 1-W B b := by
    have hu := W_left B b
    rw [ridge,Matrix.add_mul,Matrix.one_mul,←ridge_product] at hu
    exact eq_sub_of_add_eq' hu
  change rt (mask 0 b * (normal X)⁻¹) = _
  rw [normal,woodbury,he,mul_sub,mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc (mask 0 b) Xᴴ,hx,rt_sub,
    rt,rt,trace_mul_cycle,h,trace_sub,trace_one,Complex.sub_re,Complex.natCast_re]
  rfl

theorem erasure_eq [Nonempty ι] (B : Matrix κ ι ℂ) (hp : 0 < p) :
    erasure p B = 1 - cross p B B / Fintype.card ι := by
  have h : E p (fun b => rt (W B b)) = rt (T p B) := by
    simpa only [one_mul] using (T_rt B p 1).symm
  unfold erasure
  simp_rw [trace_selected]
  rw [E_sub,size_mean,E_sub,E_const,h,←self_trace]
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mmse [Nonempty ι] [Nonempty κ] (B : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1)
    (hg : 0 < γ) (hr : 0 < ρ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Bᴴ * B) = ρ * Fintype.card ι)
    (hb : Benchmark γ p ρ e) : 1-e ≤ erasure p B := by
  rw [erasure_eq B hp]
  apply sub_le_sub_left
  have h1 := (div_lt_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card ι:ℝ))).mpr
    (show cross p B B < 1 * Fintype.card ι by rw [one_mul]; exact cross_lt ⟨hp.le,hq.le⟩ B)
  exact benchmark_mono hg hp hq hr h1 hb (dual_estimate B hp hq hγ he)

end ManovaMoments
