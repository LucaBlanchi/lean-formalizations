module
public import Proofs.Atlas
public import Proofs.Quotient
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise Manifold ContDiff
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

def NSS (G : Type) [Group G] [TopologicalSpace G] :=
  ∃ V ∈ 𝓝 (1 : G), ∀ x : G, (∀ n : ℤ, x^n ∈ V) → x = 1

def HasLie (G : Type) [Group G] [TopologicalSpace G] :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E G), LieGroup 𝓘(ℝ,E) ∞ G

theorem instrument (h : NSS G) : ∃ I : Finset G, Nonempty (Probe G (I → ℝ)) := by
  obtain ⟨V,v,a⟩ := h
  obtain ⟨W,o,b,j⟩ := triple (C:={(1:G)}) isCompact_singleton isOpen_interior.isClosed_compl
    (B:=(interior V)ᶜ) (by
      rw [disjoint_compl_right_iff_subset]
      simpa using mem_interior_iff_mem_nhds.mpr v)
  obtain ⟨U,u,c⟩ := shrink (o.mem_nhds (b (show (1:G) ∈ {1} from rfl)))
  have s : Isolated U := by
    intro x ne
    by_contra! p
    have q : (closure U)^3 ⊆ V := (Set.pow_subset_pow_left c).trans
      ((disjoint_compl_right_iff_subset.mp j).trans interior_subset)
    apply ne
    apply a
    rintro (n|n)
    · simpa using q (p n)
    · rw [zpow_negSucc]
      apply q
      apply reverse_pow _ (p _)
      intro y hy
      exact (show MapsTo (fun z : G => z⁻¹) U U from fun z hz =>
        (show z ∈ U⁻¹ by rwa [u.sym])).closure continuous_inv hy
  exact read u s (sensor u s).some

theorem nss_lie (h : NSS G) : HasLie G := by
  obtain ⟨I,⟨d⟩⟩ := instrument h
  let c := d.coordinates.some
  exact ⟨d.tangent,inferInstance,inferInstance,inferInstance,c.space,c.lie⟩

theorem yamabe (u : U ∈ 𝓝 (1:G)) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧ ∃ N : Subgroup D, ∃ _ : N.Normal,
      IsCompact (N : Set D) ∧ (N.map D.subtype : Set G) ⊆ U ∧ HasLie (D ⧸ N) := by
  obtain ⟨D,o,N,n,k,b,h⟩ := quotient u
  have : LocallyCompactSpace D := (D.isClosed_of_isOpen o).locallyCompactSpace
  have : IsClosed (N : Set D) := k.isClosed
  exact ⟨D,o,N,n,k,b,nss_lie h⟩
end Gleason
