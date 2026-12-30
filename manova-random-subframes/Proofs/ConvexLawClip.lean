module

public import Proofs.ConvexLawTangent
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
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

def invGram (X : Matrix κ ι ℂ) := (1+Xᴴ*X)⁻¹

omit [DecidableEq κ] in
theorem invGram_psd (X : Matrix κ ι ℂ) : PosSemidef (invGram X) :=
  (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self X)).inv.posSemidef

theorem invGram_small (X : Matrix κ ι ℂ) : PosSemidef (1-invGram X) := by
  rw [invGram,woodbury,sub_sub_cancel]
  exact (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose X)).inv.posSemidef.conjTranspose_mul_mul_same _

omit [DecidableEq κ] in
theorem lever (X : Matrix κ ι ℂ) : invGram X * (Xᴴ * X) = 1-invGram X := by
  have he := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self X)).isUnit)
  rw [Matrix.mul_add,Matrix.mul_one] at he
  exact eq_sub_of_add_eq' he

theorem clip_trace (X : Matrix κ ι ℂ) (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, d i < 1 → ∀ j, X i j = 0) : rt (1-invGram X) ≤ ∑ i, d i := by
  let V := X*invGram X*Xᴴ
  have he : rt (1-invGram X) = rt V := by
    rw [←lever,rt,←Matrix.mul_assoc,trace_mul_cycle]
    rfl
  have hs : PosSemidef (1-V) := by
    have hh := woodbury Xᴴ
    rw [conjTranspose_conjTranspose] at hh
    unfold V invGram
    rw [←hh]
    exact (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose X)).inv.posSemidef
  rw [he,rt,trace,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : d i < 1
  · simpa [V,Matrix.mul_apply,hx i hi] using hd i
  have hv := (Complex.nonneg_iff.mp (hs.diag_nonneg (i:=i))).1
  rw [Matrix.sub_apply,one_apply_eq,Complex.sub_re,Complex.one_re] at hv
  exact (sub_nonneg.mp hv).trans (not_lt.mp hi)

theorem clip (S : Mat ι) (X : Matrix κ ι ℂ) (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, d i < 1 → ∀ j, X i j = 0)
    (hK : 0 ≤ K) (hs : PosSemidef ((K:ℂ) • (1:Mat ι) - Sᴴ*S)) :
    ∃ H : Mat ι, H.PosSemidef ∧ PosSemidef (S*Sᴴ-H) ∧
      rt (S*Sᴴ-H) ≤ K * ∑ i, d i ∧ rt (H*(Xᴴ*X)) ≤ ∑ i, d i := by
  let R := invGram (X*S)
  have he := clip_trace (X*S) d hd (fun i hi j => by simp [Matrix.mul_apply,hx i hi])
  have ht := invGram_small (X*S)
  have hm : S*Sᴴ - S*R*Sᴴ = S*(1-R)*Sᴴ := by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  refine ⟨S*R*Sᴴ,(invGram_psd _).mul_mul_conjTranspose_same S,hm ▸ ?_,?_,?_⟩
  · exact ht.mul_mul_conjTranspose_same S
  · have hh := trace_pos_mul hs ht
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,rt_sub,rt_smul] at hh
    rw [hm,rt,trace_mul_cycle]
    exact (sub_nonneg.mp hh).trans (mul_le_mul_of_nonneg_left he hK)
  · apply le_trans _ he
    rw [←lever,rt,Matrix.mul_assoc,Matrix.mul_assoc S,trace_mul_comm,conjTranspose_mul]
    simp only [rt,R,Matrix.mul_assoc]
    exact le_rfl

end ConvexLaw

end ManovaMoments
