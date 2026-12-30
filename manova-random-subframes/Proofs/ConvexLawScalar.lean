module

public import Proofs.ConvexLawSlope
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

theorem support_exists (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hc : ContinuousOn f (Set.Ici 0)) (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ (c K : ℝ) (h : ℝ → ℝ), ContinuousOn h (Set.Icc (0:ℝ) M) ∧
      Support (fun x => f x-c*x) h M ε K := by
  obtain ⟨c,hg,hd,hmin⟩ := tilt hf hm
  let g := fun x => f x-c*x
  have cg : ContinuousOn g (Set.Ici 0) := hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (cg.mono (show Set.Icc (0:ℝ) (M+1) ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self))) ε he
  let t := min (δ/2) 1
  have ht : 0 < t := lt_min (half_pos hδ) zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have htδ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc' : ContinuousOn (secant g t) (Set.Icc (0:ℝ) M) := by
    have hg' := cg.comp (f:=fun x => x+t) (continuousOn_id.add continuousOn_const)
      (show Set.MapsTo _ (Set.Icc (0:ℝ) M) (Set.Ici 0) from fun _ hx => add_nonneg hx.1 ht.le)
    exact ((cg.mono Set.Icc_subset_Ici_self).sub hg').div_const _
  obtain ⟨x,hx,hk⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hm) hc'
  have hn (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) M) : 0 ≤ secant g t y :=
    div_nonneg (sub_nonneg.mpr (hd ⟨hy.1,by linarith [hy.2]⟩
      ⟨add_nonneg hy.1 ht.le,add_le_add hy.2 ht'⟩ (le_add_of_nonneg_right ht.le))) ht.le
  refine ⟨c,secant g t x,secant g t,hc',hn x hx,hmin,fun y hy => ⟨hn _ hy,hk hy⟩,?_⟩
  intro u hux y hy
  refine secant_le hg hd hux hy.1 ht ht' he.le ?_
  have hdist : dist u (u+t) < δ := by simpa [Real.dist_eq,abs_of_pos ht] using htδ
  have hdist' := hu u ⟨hux.1,by linarith [hux.2]⟩ (u+t)
    ⟨add_nonneg hux.1 ht.le,add_le_add hux.2 ht'⟩ hdist
  rw [Real.dist_eq] at hdist'
  exact (le_abs_self _).trans hdist'.le

end ConvexLaw

end ManovaMoments
