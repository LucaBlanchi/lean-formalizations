module
public import Proofs.Covering
public import Proofs.Fifth

@[expose] public section
noncomputable section
namespace Gleason
open Set Filter Topology Classical
open scoped Manifold ContDiff
open Grid

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem rank_mono (e : OpenPartialHomeomorph E F) (x : E) (hx : x ∈ e.source) :
    Module.finrank ℝ E ≤ Module.finrank ℝ F := by
  let A : Space (Module.finrank ℝ E) ≃L[ℝ] E :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm
  let B : F ≃L[ℝ] Space (Module.finrank ℝ F) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let g (v : Space (Module.finrank ℝ E)) := A v+x
  have t : Continuous g := A.continuous.add continuous_const
  have h : g ⁻¹' e.source ∈ 𝓝 0 :=
    (e.open_source.preimage t).mem_nhds (by simpa [g])
  apply dimension_sharp (B ∘ e ∘ g) h
  · exact B.continuous.comp_continuousOn (e.continuousOn.comp t.continuousOn (fun _ hz => hz))
  intro a ha b hb k
  exact A.injective (add_right_cancel (e.injOn ha hb (B.injective k)))

theorem rank_of_charts {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ChartedSpace F X]
    (x : X) : Module.finrank ℝ E = Module.finrank ℝ F := by
  let e := (chartAt E x).symm.trans (chartAt F x)
  have he : chartAt E x x ∈ e.source := by
    refine ⟨(chartAt E x).map_source (mem_chart_source _ _),?_⟩
    change (chartAt E x).symm (chartAt E x x) ∈ (chartAt F x).source
    rw [(chartAt E x).left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _
  exact le_antisymm (rank_mono e _ he) (rank_mono e.symm _ (e.map_source he))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem exact_rank (n : ℕ) [ChartedSpace (Fin n → ℝ) G] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E G),
      Module.finrank ℝ E = n ∧ LieGroup 𝓘(ℝ,E) ∞ G := by
  obtain ⟨E,i,j,h,t,w⟩ := hilbert (G:=G) n
  exact ⟨E,i,j,h,t,by simpa using rank_of_charts (E:=E) (F:=Fin n → ℝ) (1:G),w⟩
end Gleason
