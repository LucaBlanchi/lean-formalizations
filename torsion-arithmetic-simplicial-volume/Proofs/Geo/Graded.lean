module

public import Proofs.Geo.Class

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m : ℕ}

theorem layers_weighted (c : Chains R X m) (s : Finset ℕ) :
    layers c s ≤ weighted c := by
  refine Finset.sup_le ?_
  intro d _ w hw
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hw
  apply Submodule.mem_pi.mpr
  intro j _
  exact Submodule.mem_span_singleton.mpr ⟨a.val (front d j.val), mul_comm _ _⟩

theorem graded_surjective (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    ∃ f : GradedPiece c s e →ₗ[R] capImage A α e, Function.Surjective f := by
  let W := layers c (insert e s)
  let U := (layers c s).comap W.subtype
  let g := (readBack A c (m-e)).domRestrict W
  have hr : g.range = capImage A α e := by
    rw [capImage_eq A α c hα e he]
    exact restrict_range A c hc s e he h
  let f := g.codRestrict (capImage A α e) (fun x => hr ▸ LinearMap.mem_range_self g x)
  have hk : U ≤ f.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact LinearMap.mem_ker.mp (layers_le A c hc s e he h hx)
  refine ⟨U.liftQ f hk, ?_⟩
  intro y
  have hy : y.val ∈ g.range := by rw [hr]; exact y.property
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  exact ⟨U.mkQ x, Subtype.ext hx⟩

end
end CapVolume
