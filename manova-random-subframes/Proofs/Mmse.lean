module

public import Proofs.Benchmark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e : ℝ}

theorem dual_estimate [Nonempty ι] [Nonempty κ] (B : Matrix κ ι ℂ) (hp : 0 < p) (hq : p < 1)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Bᴴ * B) = ρ * Fintype.card ι) :
    let y := cross p B B / Fintype.card ι
    y*(1-p*y) ≤ ρ*(1-p*y/γ)*(1-y) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n;exact_mod_cast Fintype.card_pos
  have hm : 0 < (Fintype.card κ:ℝ) := by exact_mod_cast Fintype.card_pos
  have hg : 0 < γ := pos_of_mul_pos_left (hγ ▸ hm : 0 < γ*n) hn.le
  let y := cross p B B / n
  let t := 1-p*y/γ
  have hd : Density p := ⟨hp.le,hq.le⟩
  have hy : 0 ≤ y := div_nonneg (cross_pos hd _) hn.le
  have hy1 : y < 1 := (div_lt_iff₀ hn).mpr (by rw [one_mul];exact cross_lt hd B)
  have hc : cross p B B = y*n := (div_mul_cancel₀ _ hn.ne').symm
  have ht : rt (T p B) = t*Fintype.card κ := by
    have hs := self_trace B p
    rw [hc,hγ] at hs
    rw [hγ]
    unfold t
    rw [sub_mul,one_mul,←mul_assoc (p*y/γ),div_mul_cancel₀ _ hg.ne']
    change p*(y*n) = γ*n - _ at hs
    change _ = γ*n - _*n
    linarith
  obtain ⟨L,hL,hE⟩ := dual_choice B hp hq.le
    (pos_of_mul_pos_left (ht ▸ T_trace_pos hd B : 0 < t*Fintype.card κ) hm.le) ht
  let r := y/(1-y)
  have hr : 0 ≤ r := div_nonneg hy (sub_pos.mpr hy1).le
  have ha := (average_test hd B L 1 r).trans hE
  rw [hc,he] at ha
  rw [hc] at hL
  have hu := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*(1+(1-p)*r) by
    have := sub_pos.mpr hq;positivity)
  have hh : y*(1-p*y)/(1-y) * n ≤ t*(ρ*n) := by
    have h : y*(1-p*y)/(1-y) * n =
        2*(1+(1-p)*r)*(y*n) - 1^2*(y*n) - (1-p)*r^2*(n-y*n) := by
      unfold r
      field_simp [(sub_pos.mpr hy1).ne']
      ring
    rw [h]
    change _ - (1-p)*r^2*(n-y*n) ≤ t*(ρ*n) at ha
    linarith
  rw [←mul_assoc t ρ,mul_comm t ρ] at hh
  exact (div_le_iff₀ (sub_pos.mpr hy1)).mp (le_of_mul_le_mul_right hh hn)

def normal (X : Matrix κ ι ℂ) := (1:Mat ι)+Xᴴ*X

def erasure (p : ℝ) (B : Matrix κ ι ℂ) :=
  E p (fun b => rt (mask 0 b * (normal (B*mask 0 b))⁻¹)) /
    ((Fintype.card ι:ℝ)*p)

omit [Fintype ι] in
theorem mask_star (b : Bits ι) : (mask 0 b)ᴴ = mask 0 b := by
  ext i j
  by_cases h : i=j
  · subst j;cases hh : b i <;> simp [mask,bit,hh]
  simp [mask,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]

theorem mask_idem (b : Bits ι) : mask 0 b * mask 0 b = mask 0 b := by
  simpa [skew,bernVar] using mask_sq 0 b

theorem woodbury (X : Matrix κ ι ℂ) :
    ((1:Mat ι)+Xᴴ*X)⁻¹ = 1-Xᴴ*((1:Mat κ)+X*Xᴴ)⁻¹*X := by
  have h : PosDef ((1:Mat κ)+X*Xᴴ) := PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)
  apply Matrix.inv_eq_right_inv
  rw [mul_sub,mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc _ Xᴴ]
  have h' : (1 + Xᴴ*X) * Xᴴ = Xᴴ*(1+X*Xᴴ) := by rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_assoc]
  rw [h',Matrix.mul_assoc Xᴴ,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit),
    Matrix.mul_one,add_sub_cancel_right]

end ManovaMoments
