module

public import Proofs.OperatorSecant
public import Proofs.OperatorGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

theorem net (M d : ℝ) (hd : 0 < d) :
    ∃ (n : ℕ) (x : Fin (n+1) → ℝ), (∀ i, 0<x i) ∧
      ∀ t ∈ Set.Icc (0:ℝ) M, ∃ i, t ≤ x i ∧ x i ≤ t+d := by
  let n := ⌊M/d⌋₊
  let x (i : Fin (n+1)) := ((i.val:ℝ)+1)*d
  refine ⟨n,x,fun i => by unfold x;positivity,?_⟩
  intro t ht
  have hn : ⌊t/d⌋₊ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hd.le)
  refine ⟨⟨_,Nat.lt_succ_of_le hn⟩,(div_le_iff₀ hd).mp (Nat.lt_floor_add_one _).le,?_⟩
  simp only [x,add_mul,one_mul]
  exact add_le_add ((le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht.1 hd.le))) le_rfl

theorem Midpoint.approx (hf : Midpoint f) (hc : ContinuousOn f (Set.Ici 0))
    {M ε : ℝ} (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ g : ℝ → ℝ, Simple g ∧ (∀ t, 0 ≤ t → g t ≤ f t) ∧
      ∀ t ∈ Set.Icc (0:ℝ) M, f t-ε ≤ g t := by
  let r := ε/4
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.mono (show Set.Icc (0:ℝ) (M+2) ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self))) r hr
  let d := min (δ/2) 1
  have hd : 0 < d := lt_min (half_pos hδ) zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  have hdδ : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨n,x,hx,hx'⟩ := net M d hd
  let η := r/(M+2)
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨g,hg,hgf,hh⟩ := hf.grid (0:Fin (n+1)) hx hη
  refine ⟨g,hg,hgf,?_⟩
  intro t ht
  obtain ⟨i,hi,hi'⟩ := hx' t ht
  have hs : x i ∈ Set.Icc (0:ℝ) (M+2) := ⟨(hx i).le,by linarith [ht.2]⟩
  have he' : ε=4*r := by unfold r;ring
  rw [he']
  refine secant_close hg ht.1 hi hd hi' hr ?_ ?_ ?_ (hgf _ (by have := hx i;positivity))
  · have hh' := hu t (show t ∈ Set.Icc (0:ℝ) (M+2) from ⟨ht.1,by linarith [ht.2]⟩) (x i) hs
      (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith)
    rw [Real.dist_eq,abs_lt] at hh';linarith
  · have hh' := hu (x i) hs (x i+d) (show x i+d ∈ Set.Icc (0:ℝ) (M+2) from
      ⟨add_nonneg hs.1 hd.le,by linarith [ht.2]⟩)
      (by rw [Real.dist_eq,abs_of_nonpos (by linarith)];linarith)
    rw [Real.dist_eq,abs_lt] at hh';linarith
  refine le_trans (sub_le_sub_left ?_ _) (hh i)
  unfold η;rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hr.le

end Operator

end ManovaMoments
