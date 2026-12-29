module
public import Proofs.DiscreteKernel
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter Topology Classical
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]


omit [IsTopologicalGroup G] [T2Space G] in
theorem enlarge {H : Subgroup G} (h : IsOpen (H : Set G)) (q : NSS H) : NSS G := by
  obtain ⟨U,u,p⟩ := q
  refine ⟨H.subtype '' U,h.isOpenMap_subtype_val.image_mem_nhds u,?_⟩
  intro x hx
  obtain ⟨y,_,r⟩ := hx 1
  rw [zpow_one] at r
  subst x
  suffices y = 1 by rw [this,map_one]
  apply p
  intro i
  obtain ⟨z,hz,w⟩ := hx i
  rw [← map_zpow] at w
  exact (H.subtype_injective w) ▸ hz

theorem hilbert (n : ℕ) [ChartedSpace (Fin n → ℝ) G] : HasLie G := by
  have : FirstCountableTopology G := by
    constructor
    intro x
    rw [← (chartAt (Fin n → ℝ) x).symm_map_nhds_eq (mem_chart_source _ _)]
    infer_instance
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (Fin n → ℝ) G
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace (Fin n → ℝ) G
  let H := Subgroup.connectedComponentOfOne G
  have o : IsOpen (H : Set G) := isOpen_connectedComponent
  have : FirstCountableTopology H := o.isOpenEmbedding_subtypeVal.isEmbedding.firstCountableTopology
  have : ConnectedSpace H := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponent (x:=(1:G)))
  have : LocallyCompactSpace H := o.locallyCompactSpace
  have : LocallyConnectedSpace H := o.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  let c := chartAt (Fin n → ℝ) (1:G)
  have t : Continuous H.subtype := continuous_subtype_val
  have w : H.subtype ⁻¹' c.source ∈ 𝓝 (1:H) :=
    (c.open_source.preimage t).mem_nhds (mem_chart_source _ _)
  apply nss_lie
  apply enlarge o
  exact Stage.connected_nss (m:=n) (c ∘ H.subtype) w
    (c.continuousOn.comp t.continuousOn (fun _ hz => hz))
    (fun _ hx _ hy e => H.subtype_injective (c.injOn hx hy e))
end Gleason
