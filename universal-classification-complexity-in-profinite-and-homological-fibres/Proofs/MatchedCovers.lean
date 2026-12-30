module

public import Proofs.PairedChanges

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Filter CategoryTheory ProfiniteGrp
open scoped Topology

set_option maxHeartbeats 600000

def Matched {G H : Type} [Group G] [Group H] (e : Hat G ≅ Hat H)
    (U : Subgroup H) (g : G) :=
  e.hom (point G g) ∈ closure (point H '' (U : Set H))

variable {ι G H : Type} [Group G] [Group H] {u : Ultrafilter ι} {M : ι → G → H}

lemma quotient_test (N : FiniteIndexNormalSubgroup H) (a b : H) :
    testAt N (point H a) = testAt N (point H b) ↔ a⁻¹ * b ∈ N.toSubgroup := by
  change QuotientGroup.mk' N.toSubgroup a = QuotientGroup.mk' N.toSubgroup b ↔ _
  exact QuotientGroup.eq

lemma member (U : Subgroup H) (a b : H) (he : a⁻¹ * b ∈ U) :
    a ∈ U ↔ b ∈ U := by
  constructor
  · intro h; simpa using U.mul_mem h he
  intro h; simpa using U.mul_mem h (U.inv_mem he)

lemma closure_test (U : Subgroup H) [U.FiniteIndex] (z : Hat H)
    (hz : z ∈ closure (point H '' (U : Set H))) (a : H)
    (he : testAt (FiniteIndexNormalSubgroup.ofSubgroup U.normalCore) z =
      testAt (FiniteIndexNormalSubgroup.ofSubgroup U.normalCore) (point H a)) :
    a ∈ U := by
  let N := FiniteIndexNormalSubgroup.ofSubgroup U.normalCore
  let f := testAt N
  let S := point H '' (U : Set H)
  have hc : IsClosed (⇑f '' S) := (Set.toFinite _).isClosed
  have hh : f z ∈ ⇑f '' S :=
    closure_minimal (s:=S) (t:=⇑f ⁻¹' (⇑f '' S)) (Set.subset_preimage_image _ _)
      (hc.preimage f.hom.continuous_toFun) hz
  obtain ⟨_,⟨b,hb,rfl⟩,he'⟩ := hh
  exact (member U b a (U.normalCore_le ((quotient_test N b a).mp (he'.trans he)))).mp hb

lemma cover (h : Consistent u M) (U : Subgroup H) [U.FiniteIndex] :
    ∀ᶠ i in (u : Filter ι), ∀ g, h.extend (point G g) ∈ closure (point H '' (U : Set H)) ↔
      M i g ∈ U := by
  let N := FiniteIndexNormalSubgroup.ofSubgroup U.normalCore
  obtain ⟨φ,hφ,hM⟩ := h.limit_probe (testAt N)
  filter_upwards [hM] with i hi g
  rw [h.extend_point]
  refine ⟨fun hz => closure_test U _ hz _ ((hφ g).trans (hi g).symm),fun hg => ?_⟩
  apply mem_closure_of_tendsto (approaches (M:=M) (u:=u) g)
  filter_upwards [hM] with j hj
  exact ⟨_,(member U _ _ (U.normalCore_le ((quotient_test N _ _).mp
    ((hi g).trans (hj g).symm)))).mp hg,rfl⟩

lemma all_covers (h : Consistent u M) {τ : Type} [Finite τ]
    (U : τ → Subgroup H) [∀ t, (U t).FiniteIndex] :
    ∀ᶠ i in (u : Filter ι), ∀ t g, h.extend (point G g) ∈
      closure (point H '' (U t : Set H)) ↔ M i g ∈ U t :=
  eventually_all.mpr (fun t => cover h (U t))

end ProfiniteFibres.Dilation
