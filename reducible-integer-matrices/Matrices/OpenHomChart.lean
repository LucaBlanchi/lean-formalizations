module

public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Maps.Basic

@[expose] public section

namespace Matrices
open Topology

/-- Continuity of a group homomorphism can be checked on one open chart through the identity. -/
theorem hom_continuous_open_chart {G H X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulOneClass H] [TopologicalSpace H] [ContinuousMul H]
    [TopologicalSpace X] (f : G →* H) (s : X → G) (hs : IsOpenEmbedding s)
    (x : X) (hx : s x = 1) (hc : Continuous (f ∘ s)) : Continuous f := by
  apply continuous_of_continuousAt_one f
  have h := hs.continuousAt_iff.mp (hc.continuousAt (x := x))
  rwa [hx] at h

end Matrices
