module

public import Proofs.HaarNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}
variable {m n : ℕ} {δ C K D : ℝ}

theorem loss (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ))
    (hk : 0 < K) (hu : UpperControl δ 1 C) (hl : LowerControl δ 1 K)
    (F Z : Matrix (Fin m) (Fin n) ℂ) (hm : 0<m) (hn : 0<n) (hγ : (m:ℝ)=γ*n)
    (hf : Normalized F Z) (hD : 0 ≤ D)
    (hcost : diagCost (Zᴴ*Z) γ + offFourth (Zᴴ*Z) ≤ D) :
    subframeLoss γ F ≤ K*(C*(D/δ)) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ha : (Fintype.card (Fin m):ℝ)=γ*Fintype.card (Fin n) := by simpa
  have h1 := hd.trans_le hg.1
  have h2 := hg.2.trans_lt (sub_lt_self _ hd)
  have h3 := hg.1.trans h2.le
  obtain ⟨e,hb,_⟩ := benchmark_exists h1 h1 h2 zero_lt_one
  have he := unit_rt F hf.unit
  have hs := stability F h1 h2 h1 zero_lt_one ha he hf.pos hb
  rw [mul_assoc] at hs
  have hp : 0 ≤ mmseGap γ 1 e F := sub_nonneg.mpr (mmse _ h1 h2 h1 zero_lt_one ha
    (scaled_energy F _ zero_le_one he) hb)
  have ht := hcost.trans (le_div_self hD hd h3)
  have hc : sqm ((Real.sqrt 1:ℂ) • F - (Real.sqrt (1/γ):ℂ) • Z) ≤ 1/γ * (D/δ) := by
    have hh := (le_add_of_nonneg_right (offFourth_pos _)).trans hcost
    refine (hf.close γ 1 h1 zero_lt_one).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
    rw [show 1/γ^2*D = 1/γ*(D/γ) by field_simp]
    gcongr; exact hg.1
  have hh := upper_compare F h1 h2 h1 h2 zero_lt_one ha he Z hf.ortho _ ht hc hb
  rw [one_mul] at hh
  have hu' := hu _ _ _ hg hg ⟨zero_le_one,le_refl 1⟩
  have hl' := hl _ _ _ _ hg hg ⟨by linarith,le_refl 1⟩ hb
  exact hs.trans (mul_le_mul hl' (hh.trans
    (mul_le_mul_of_nonneg_right hu' (div_nonneg hD hd.le))) (by positivity) hk.le)



end Haar

end ManovaMoments
