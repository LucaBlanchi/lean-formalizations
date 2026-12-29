module
public import Proofs.Flow
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Probe
variable (d : Probe G E)
variable {I : Type} {F : Ultrafilter I} {g : I → G} {r : I → ℝ} {v : E}
local notation "L" => (F : Filter I)


omit [IsTopologicalGroup G] in theorem mulVel {J : Type} {l : Filter J} {x y : J → G}
    {t : J → ℝ} {a b : E} (hy : Tendsto y l (𝓝 1))
    (p : Tendsto (fun i => t i • d.p (x i)) l (𝓝 a))
    (q : Tendsto (fun i => t i • d.p (y i)) l (𝓝 b)) :
    Tendsto (fun i => t i • d.p (x i*y i)) l (𝓝 (a+b)) := by
  let f := fun i => t i • (d.p (x i*y i) - d.p (y i) - d.p (x i))
  have z : Tendsto f l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr;intro ε he
    let δ := ε/(‖a‖+1)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [hy.eventually (d.flat δ hδ),p.norm.eventually
      (gt_mem_nhds (show ‖a‖ < ‖a‖+1 by linarith))] with i h k
    rw [dist_zero_right]
    change ‖t i • _‖ < _
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (h _) (norm_nonneg (t i))).trans_lt ?_
    rw [mul_left_comm,← norm_smul]
    exact (mul_lt_mul_of_pos_left k hδ).trans_eq (div_mul_cancel₀ _ (by positivity))
  simpa only [f,smul_sub,sub_add_cancel,zero_add] using (z.add p).add q

omit [IsTopologicalGroup G] in theorem Flow.zero {d : Probe G E} (f : d.Flow v) : f.α 0 = 1 :=
  mul_left_cancel ((f.add 0 0).symm.trans (by simp : f.α (0+0) = f.α 0 * 1))

variable [LocallyCompactSpace G] [T2Space G]
def tangent : Submodule ℝ E where
  carrier := {x | Nonempty (d.Flow x)}
  zero_mem' := ⟨fun _ => 1, by simp, continuous_const, by simp [d.one]⟩
  add_mem' := by
    rintro a b ⟨f⟩ ⟨h⟩
    let D := Ultrafilter.of (𝓝[≠] (0:ℝ))
    have l : (D : Filter ℝ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
    have c := (f.cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
    have e := (h.cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
    rw [f.zero] at c
    rw [h.zero] at e
    apply d.integrated (by simpa only [one_mul] using c.mul e :
      Tendsto (fun i => f.α i*h.α i) (D : Filter ℝ) (𝓝 1)) (r:=fun t => t⁻¹)
    exact d.mulVel e (f.slope.mono_left l) (h.slope.mono_left l)
  smul_mem' := by
    rintro a b ⟨f⟩
    let D := Ultrafilter.of (𝓝[≠] (0:ℝ))
    have l : (D : Filter ℝ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
    have c := (f.cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
    rw [f.zero] at c
    apply d.integrated c (r:=fun t => a*t⁻¹)
    simpa only [smul_smul] using (f.slope.mono_left l).const_smul a

end Probe
end Gleason
