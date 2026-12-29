module
public import Proofs.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
variable [LocallyCompactSpace G] [T2Space G] [FiniteDimensional ℝ E]
variable {x y : I → G} {u w : d.tangent}

open intervalIntegral
open scoped ContDiff

theorem smoothRep {M : ℝ → E →L[ℝ] E} (h : Continuous M) (z : M 0 = 1)
    (a : ∀ t s, M (t+s) = M t * M s) : ContDiff ℝ ∞ M := by
  let := FiniteDimensional.complete ℝ E
  let A (t : ℝ) := ∫ s in (0:ℝ)..t, M s
  have b (x : ℝ) : HasDerivAt A (M x) x :=
    integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have eq (s t : ℝ) : M t * A s = A (t+s) - A t := by
    unfold A
    rw [integral_interval_sub_left (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
    let P := ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (M t)
    change P _ = _
    rw [← P.intervalIntegral_comp_comm (h.intervalIntegrable _ _)]
    change (∫ x in (0:ℝ)..s, M t * M x) = _
    simp_rw [← a]; rw [integral_comp_add_left,add_zero]
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa
  | succ n ih =>
    let S : Submodule ℝ (E →L[ℝ] E) := {
      carrier := {u | ContDiff ℝ ((n:WithTop ℕ∞)+1) (fun x => M x * u)}
      add_mem' := fun {u v} hu hv => by
        simp only [mem_ofPred_eq,mul_add] at *
        exact hu.add hv
      zero_mem' := by simp; exact contDiff_const
      smul_mem' := fun c u hu => by
        simp only [mem_ofPred_eq,mul_smul_comm] at *
        exact ContDiff.smul (contDiff_const (c:=c)) hu }
    have dA : ContDiff ℝ ((n:WithTop ℕ∞)+1) A := by
      rw [contDiff_succ_iff_deriv]
      exact ⟨fun x => (b x).differentiableAt,by simp,by rwa [show deriv A = M from funext fun x => (b x).deriv]⟩
    have mem (s : ℝ) : A s ∈ S := by
      change ContDiff ℝ ((n:WithTop ℕ∞)+1) (fun x => M x * A s)
      simp_rw [eq]
      exact (dA.comp (contDiff_id.add contDiff_const)).sub dA
    have t : M 0 ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto
      (b 0).tendsto_slope_zero (Eventually.of_forall fun x => S.smul_mem _ (S.sub_mem (mem _) (mem _)))
    change ContDiff ℝ ((n:WithTop ℕ∞)+1) (fun x => M x * M 0) at t
    simpa [z] using t

theorem Ad_flow (u : d.tangent) : ContDiff ℝ ∞ (fun t => d.Ad ((d.line u).α t)) :=
  smoothRep (d.Ad_cont.comp (d.line u).cont) (by rw [Flow.zero,d.Ad_one];rfl)
    (fun t s => by rw [Flow.add,d.Ad_mul]; rfl)
end Probe
end Gleason
