module

public import Proofs.ConvexLawEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable [Nonempty ι] [Nonempty κ] {m : Option ℕ} {e δ A₀ : ℝ}
  (hv : Valid (Fintype.card ι) p m)
include hv

omit [Nonempty κ] in
theorem Valid.transfer_gap (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι)
    (hr : 0 < ρ) (error : Bool) (γ e : ℝ) :
    |gapTerm error m γ p ρ e F - gapTerm error none γ p ρ e F| ≤
      offset ρ (Fintype.card ι) / p := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hp := hv.hp
  cases m with
  | none => rw [sub_self,abs_zero,offset];positivity
  | some k =>
    rw [offset,div_right_comm,le_div_iff₀ hn,mul_comm _ (Fintype.card ι:ℝ)]
    have hk := hv.count k rfl
    cases error
    · simp only [gapTerm,Bool.false_eq_true,↓reduceIte,capGap,sub_sub_sub_cancel_left]
      exact uniform_log F hp hv.hq hr hk he
    simp only [gapTerm,↓reduceIte,mmseGap,sub_sub_sub_cancel_right]
    rw [abs_sub_comm]
    exact uniform_trace _ hp hv.hq hk (scaled_energy F _ hr.le he)

theorem Valid.rigid (F : Matrix κ ι ℂ) (hd : 0 < δ)
    (hg : γ ∈ Set.Icc δ (1-δ)) (hp : p ∈ Set.Icc δ (1-δ)) (hr : ρ ∈ Set.Icc δ A₀)
    (hc : 0 < M) (hk : 0 < K) (hl : LowerControl δ A₀ K) (hu : UpperControl δ A₀ M)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (he : rt (Fᴴ*F) = Fintype.card ι)
    (h : PosDef (F*Fᴴ)) (hb : Benchmark γ p ρ e) (error : Bool) :
    let x := subframeLoss γ F/Fintype.card ι
    let y := gapTerm error m γ p ρ e F
    let a := offset ρ (Fintype.card ι)/δ
    0 ≤ x ∧ x ≤ 2*K*(y+a) ∧ -a ≤ y ∧ y ≤ A₀*M*x+a := by
  let y := gapTerm error none γ p ρ e F
  let d := subframeLoss γ F
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n;positivity
  have hh : d ≤ 2*K*(n*y) ∧ n*y ≤ A₀*M*d := by
    cases error
    · exact ⟨lower_cap F hd hg hp hr hk hl hγ he h hb,upper_cap F hd hg hp hr hc hu hγ he h hb⟩
    exact rigid_gap F hd hg hp hr hc hk hl hu hγ he h hb
  have hx : 0 ≤ d/n := div_nonneg
    (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (add_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _))) hn.le
  have h1 : d/n ≤ 2*K*y := by
    rw [div_le_iff₀ hn];simpa only [mul_assoc,mul_comm,mul_left_comm] using hh.1
  have h2 : y ≤ A₀*M*(d/n) := by
    rw [←mul_div_assoc,le_div_iff₀ hn,mul_comm y];exact hh.2
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right (hx.trans h1) (by positivity)
  have he' := (hv.transfer_gap F he (hd.trans_le hr.1) error γ e).trans
    (div_le_div_of_nonneg_left (by unfold offset;have := hd.trans_le hr.1;positivity) hd hp.1)
  have h3 := abs_le.mp he'
  dsimp only
  refine ⟨hx,h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),?_,?_⟩ <;>
    unfold y at * <;> linarith

end ConvexLaw

end ManovaMoments
