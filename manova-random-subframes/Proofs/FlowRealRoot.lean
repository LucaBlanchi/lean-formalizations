module

public import Proofs.FlowRealLower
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

variable {v y : ℝ}

theorem flux_diff (hv : 0 ≤ v) (hx : Density s) (hy : Density y) :
    flux p v s - flux p v y = (s-y)*((1-p)+p*(1+v)/((1+v*s)*(1+v*y))) := by
  have := hx.1
  have := hy.1
  unfold flux volume load;field_simp;ring

theorem real_root (hg : Density γ) (hp : Density p) (hq : p < 1) (hv : 0 ≤ v) :
    ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ Law γ p v y := by
  have hc : ContinuousOn (flux p v) (Set.Icc (0:ℝ) 1) := by
    refine continuousOn_of_forall_continuousAt fun y hy => ?_
    have := hy.1
    unfold flux volume load
    fun_prop (disch := positivity)
  have he : flux p v 1 = 1 := by unfold flux volume load;field_simp;ring
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc zero_le_one hc
    (show γ ∈ Set.Icc (flux p v 0) (flux p v 1) by simpa [he,show flux p v 0=0 by simp [flux,volume,load]] using hg)
  refine ⟨y,⟨hy,(law_real hv hy).mpr hy'.symm⟩,?_⟩
  rintro x ⟨hx,hl⟩
  have ht := flux_diff (p:=p) hv hx hy
  rw [←(law_real hv hx).mp hl,hy',sub_self] at ht
  have := hx.1
  have := hy.1
  have := hp.1
  have := sub_pos.mpr hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right (by positivity))

end Flow

end ManovaMoments
