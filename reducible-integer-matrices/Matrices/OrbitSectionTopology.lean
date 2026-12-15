module

public import Matrices.OrbitSection
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

namespace Matrices
open Set MeasureTheory
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

 theorem exists_open_small_cover [LindelofSpace X] [Nonempty X]
    (hl : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g : G, g • y ∈ U → g = 1) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ x, ∃ n, x ∈ U n) ∧
      ∀ n, ∀ x ∈ U n, ∀ g : G, g • x ∈ U n → g = 1 := by
  classical
  choose U hU hx hs using hl
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  exact ⟨fun n => U (f n),fun n => hU (f n),
    fun x => mem_iUnion.mp (hf (mem_univ x)),fun n => hs (f n)⟩

 theorem exists_measurable_fundamental_domain [LindelofSpace X] [Nonempty X]
    [Countable G] [MeasurableSpace X] [BorelSpace X] [MeasurableConstSMul G X]
    (hl : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g : G, g • y ∈ U → g = 1) (μ : Measure X) :
    ∃ D : Set X, MeasurableSet D ∧ IsFundamentalDomain G D μ := by
  obtain ⟨U,hU,hc,hs⟩ := exists_open_small_cover hl
  refine ⟨firstOrbitDomain (G := G) U,firstOrbitDomain_measurable U
    (fun n => (hU n).measurableSet),firstOrbitDomain_fundamental U
    (fun n => (hU n).measurableSet) ?_ hs μ⟩
  intro x
  obtain ⟨n,hn⟩ := hc x
  exact ⟨n,1,by simpa only [one_smul] using hn⟩

 theorem free_proper_action_local [T2Space X] [LocallyCompactSpace X]
    [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g : G, g • y ∈ U → g = 1 := by
  obtain ⟨V,hV,hsmall⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G x
  obtain ⟨U,hUV,hU,hx⟩ := mem_nhds_iff.mp hV
  refine ⟨U,hU,hx,?_⟩
  intro y hy g hgy
  exact hfree g x (hsmall g ⟨g • y,⟨y,hUV hy,rfl⟩,hUV hgy⟩)

end
end Matrices
