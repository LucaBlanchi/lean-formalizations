module
public import Proofs.Regular
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem peter [CompactSpace G] {h : G} (ne : h ≠ 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
      FiniteDimensional ℝ E ∧
      ∃ ρ : G → E → E, Continuous (fun p : G × E => ρ p.1 p.2) ∧
        (∀ x, ρ 1 x = x) ∧ (∀ g k x, ρ (g*k) x = ρ g (ρ k x)) ∧
        (∀ g x, ‖ρ g x‖ = ‖x‖) ∧ (∀ g x y, ρ g (x+y) = ρ g x + ρ g y) ∧
        (∀ g (r : ℝ) x, ρ g (r • x) = r • ρ g x) ∧ ∃ x, ρ h x ≠ x := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let π := regular (G := G)
  obtain ⟨z,m⟩ := moved ne
  obtain ⟨V,fd,i,x,hx,mx⟩ := π.detect m
  let ρ (g : G) (v : V) : V := ⟨π.act g v,i g v v.property⟩
  refine ⟨V,inferInstance,inferInstance,fd,ρ,?_,fun v => Subtype.ext (π.one v),
    fun g k v => Subtype.ext (π.mul g k v),fun g v => (π.act g).norm_map v,
    fun g v w => Subtype.ext (map_add (π.act g) v.val w.val),
    fun g r v => Subtype.ext (map_smul (π.act g) r v.val),⟨x,hx⟩,fun e =>
      mx (congrArg Subtype.val e)⟩
  exact (π.cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
end Gleason
