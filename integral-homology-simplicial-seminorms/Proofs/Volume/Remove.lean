module
public import Proofs.Volume.Lob
public import Mathlib.Analysis.Analytic.IsolatedZeros
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma remove_point {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : ∀ᶠ t in 𝓝[≠] a, HasDerivAt f (g t) t) : HasDerivAt f (g a) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [Metric.tendsto_nhds]
  intro ε he
  have hd := eventually_nhdsWithin_iff.mp h
  obtain ⟨δ,hδ,k⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (Metric.continuousAt_iff'.mp hg ε he))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)] with b hb hb'
  change b ≠ a at hb
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb'
  have kc {y : ℝ} (hl : -δ < y-a) (hu : y-a < δ) :
      (y ≠ a → HasDerivAt f (g y) y) ∧ dist (g y) (g a) < ε :=
    k (by rw [Real.dist_eq,abs_lt]; exact ⟨hl,hu⟩)
  have hc {y : ℝ} (hl : -δ < y-a) (hu : y-a < δ) : ContinuousAt f y := by
    by_cases e : y = a
    · exact e.symm ▸ hf
    exact ((kc hl hu).1 e).continuousAt
  rcases hb.lt_or_gt with lt|lt
  · obtain ⟨c,⟨hc₁,hc₂⟩,e⟩ := exists_hasDerivAt_eq_slope f g lt
      (fun x hx => (hc (y:=x) (by linarith [hx.1]) (by linarith [hx.2])).continuousWithinAt)
      (fun x hx => (kc (y:=x) (by linarith [hx.1]) (by linarith [hx.2])).1 hx.2.ne)
    rw [slope_comm,slope_def_field,← e]
    exact (kc (y:=c) (by linarith) (by linarith)).2
  obtain ⟨c,⟨hc₁,hc₂⟩,e⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun x hx => (hc (y:=x) (by linarith [hx.1]) (by linarith [hx.2])).continuousWithinAt)
    (fun x hx => (kc (y:=x) (by linarith [hx.1]) (by linarith [hx.2])).1 hx.1.ne')
  rw [slope_def_field,← e]
  exact (kc (y:=c) (by linarith) (by linarith)).2

end ZeroSeminorm.Vol
