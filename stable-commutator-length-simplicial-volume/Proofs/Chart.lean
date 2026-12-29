module
public import Proofs.Support
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
open Set Filter Topology
abbrev Chart := Fin 3 → ℝ

theorem chart_unit (c : Chart) (hc : ∀ i, |c i| ≤ 1/2) :
    ∃ u : V, dot u u = 1 ∧ ∀ i : Fin 3, u i.castSucc = c i := by
  let t := 1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  have bd (i) : c i ^ 2 ≤ 1/4 := by nlinarith [hc i,sq_abs (c i),abs_nonneg (c i)]
  have ht : 0 ≤ t := by unfold t; linarith [bd 0,bd 1,bd 2]
  refine ⟨![c 0,c 1,c 2,Real.sqrt t],?_,?_⟩
  · simp [dot,Fin.sum_univ_succ,← sq,Real.sq_sqrt ht]
    unfold t
    ring
  · intro i; fin_cases i <;> rfl

/-- A point of a dense set in each prescribed annular sector. -/
theorem sector {a : V} (dense : DenseRange (fun z => proj a (point z)))
    (c : Chart) (hc : ∀ i, |c i| ≤ 1/2)
    {r b ε : ℝ} (hr : 0 < r) (hb : r < b) (he : 0 < ε) :
    ∃ z, let w := proj a (point z)
         r < len w ∧ len w < b ∧ ∀ i : Fin 3, |direction w i.castSucc - c i| < ε := by
  obtain ⟨u,hu,hu'⟩ := chart_unit c hc
  let t := (r+b)/2
  have ht : 0 < t := by unfold t; linarith
  let v := t • u
  obtain ⟨hl,hd⟩ := unit_scaled hu t ht
  change len v = t at hl
  change direction v = u at hd
  have h₁ : ∀ᶠ w in 𝓝 v, r < len w :=
    len_cont.continuousAt.eventually (lt_mem_nhds (by rw [hl]; unfold t; linarith))
  have h₂ : ∀ᶠ w in 𝓝 v, len w < b :=
    len_cont.continuousAt.eventually (gt_mem_nhds (by rw [hl]; unfold t; linarith))
  have h₃ : ∀ᶠ w in 𝓝 v, ∀ i : Fin 3, |direction w i.castSucc - c i| < ε := by
    refine eventually_all.mpr fun i => ?_
    have hcont : ContinuousAt (fun w => |direction w i.castSucc - c i|) v :=
      (((continuous_apply _).continuousAt.comp (dir_cont (hl.symm ▸ ht))).sub
        continuousAt_const).abs
    exact hcont.eventually (gt_mem_nhds (by simp [hd,hu',he]))
  obtain ⟨_,⟨z,rfl⟩,h⟩ := (mem_closure_iff_frequently.mp (dense v)).and_eventually (h₁.and (h₂.and h₃)) |>.exists
  exact ⟨z,h⟩

end DiagonalAmalgam.Lattice
