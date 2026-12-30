module

public import Proofs.FlowIdentity
public import Proofs.FlowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

variable {v y δ : ℝ}

theorem law_real (hv : 0 ≤ v) (hy : Density y) :
    Law γ p v y ↔ γ = flux p v y := by
  have he : flux p v y = y+p*v*y*(1-y)/(1+v*y) := by
    have := hy.1
    unfold flux volume load;field_simp;ring
  rw [he,Law]
  norm_cast

theorem variance_eq (hf : Projection P) (hv : 0 ≤ v) (y p : ℝ) :
    E p (fun b => variance (Y P v b) y b) = (1-p)*fluct P p v y := by
  rw [fluct_formula]
  congr 1; funext b
  refine sum_congr rfl fun i _ => ?_
  have hi : Y P v b i i = ((Y P v b i i).re:ℂ) := by
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp (hf.y_pos hv b).diag_nonneg).2.symm
  unfold dormant
  nth_rw 1 [hi]
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem total_bound (hd : 0 < δ) (ha : a<1) (R : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ p ∈ Set.Icc δ a, ∀ v ∈ Set.Icc δ R, ∀ y, Density y →
      totalCost p v y/(1-p) ≤ K := by
  have ht := (isCompact_Icc (a:=δ) (b:=a)).prod
    ((isCompact_Icc (a:=δ) (b:=R)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
  obtain ⟨K,hK⟩ := ht.bddAbove_image (f:=fun x => totalCost x.1 x.2.1 x.2.2/(1-x.1))
    (continuousOn_of_forall_continuousAt (by
      rintro ⟨p,v,y⟩ ⟨hp,hv,hy⟩
      have := hd.trans_le hp.1
      have := hd.trans_le hv.1
      have := hy.1
      have := sub_pos.mpr (hp.2.trans_lt ha)
      unfold totalCost offCost fac residual
      fun_prop (disch := simp only;positivity)))
  refine ⟨max 1 K,lt_max_of_lt_left zero_lt_one,?_⟩
  intro p hp v hv y hy
  exact (hK ⟨(p,v,y),⟨hp,hv,hy⟩,rfl⟩).trans (le_max_right _ _)

theorem real_lower (hf : Projection P) (hp : 0 < p) (hq : p < 1) (hv : 0 < v) (hy : Density y)
    (hl : Law γ p v y) (hk : totalCost p v y/(1-p) ≤ K) :
    reference P γ ≤ K*E p (fun b => variance (Y P v b) y b) := by
  have hp' : Density p := ⟨hp.le,hq.le⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk
    (E_pos hp' fun b => variance_pos (Y P v b) y b))
  rw [reference,(law_real hv.le hy).mp hl,variance_eq hf hv.le,←mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hq).ne',totalCost,add_mul]
  exact add_le_add (hf.diagonal_control hv.le hp' hy.1) (hf.off_control hv.le hp' hy.1 hv hp hq)

end Flow

end ManovaMoments
