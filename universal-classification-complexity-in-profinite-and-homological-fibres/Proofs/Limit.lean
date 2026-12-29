module

public import Proofs.Consistency
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public noncomputable section

namespace ProfiniteFibres

open Filter CategoryTheory ProfiniteGrp ProfiniteCompletion

set_option maxHeartbeats 800000
open scoped Topology

abbrev Hat (G : Type) [Group G] := completion (GrpCat.of G)

variable {ι G H : Type} [Group G] [Group H] {u : Ultrafilter ι} {M : ι → G → H}

def point (G : Type) [Group G] : G →* Hat G := (eta (GrpCat.of G)).hom

def approx (u : Ultrafilter ι) (M : ι → G → H) (g : G) : Hat H :=
  (u.map fun i => point H (M i g)).lim

omit [Group G] in
lemma approaches (g : G) :
    Tendsto (fun i => point H (M i g)) (u : Filter ι) (𝓝 (approx u M g)) := by
  rw [Tendsto,← Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

abbrev Component (K : FiniteIndexNormalSubgroup G) :=
  (diagram (GrpCat.of G)).obj K

def testAt (K : FiniteIndexNormalSubgroup G) : Hat G ⟶ Component K :=
  (ProfiniteGrp.limitCone (diagram (GrpCat.of G))).π.app K

instance (K : FiniteIndexNormalSubgroup G) : Finite (Component K) :=
  show Finite (G ⧸ K.toSubgroup) from inferInstance

lemma components {x y : Hat G} (h : ∀ K, testAt K x = testAt K y) : x = y := by
  apply Subtype.ext
  exact funext h

namespace Consistent

lemma limit_probe (h : Consistent u M) {P : ProfiniteGrp.{0}} [Finite P] (f : Hat H ⟶ P) :
    ∃ φ : G →* P, (∀ g, f (approx u M g) = φ g) ∧
      ∀ᶠ i in (u : Filter ι), ∀ g, f (point H (M i g)) = φ g := by
  obtain ⟨φ,hφ⟩ := h _ (f.hom.toMonoidHom.comp (point H))
  refine ⟨φ,?_,hφ⟩
  intro g
  apply tendsto_nhds_unique_of_eventuallyEq
    ((f.hom.continuous_toFun.tendsto _).comp (approaches (M:=M) (u:=u) g)) tendsto_const_nhds
  filter_upwards [hφ] with i hi
  exact hi g

def limitHom (h : Consistent u M) : G →* Hat H where
  toFun := approx u M
  map_one' := by
    apply components
    intro K
    obtain ⟨φ,hφ,_⟩ := h.limit_probe (testAt K)
    change (testAt K).hom (approx u M 1) = (testAt K).hom 1
    exact (hφ 1).trans ((map_one φ).trans (map_one _).symm)
  map_mul' := by
    intro a b
    apply components
    intro K
    obtain ⟨φ,hφ,_⟩ := h.limit_probe (testAt K)
    exact (hφ (a*b)).trans ((map_mul φ _ _).trans ((congrArg₂ (· * ·)
      (hφ a).symm (hφ b).symm).trans (map_mul (testAt K).hom _ _).symm))

def extend (h : Consistent u M) : Hat G ⟶ Hat H :=
  ProfiniteCompletion.lift (G:=GrpCat.of G) (P:=Hat H) (GrpCat.ofHom h.limitHom)

lemma lifted {X : GrpCat.{0}} {P : ProfiniteGrp.{0}}
    (f : X ⟶ (forget₂ ProfiniteGrp GrpCat).obj P) (x : X) :
    (lift (G:=X) (P:=P) f).hom ((eta X).hom x) = f.hom x := by
  have he := lift_eta (G:=X) (P:=P) f
  have e : (eta X ≫ (forget₂ ProfiniteGrp GrpCat).map (lift (P:=P) f)).hom x = f.hom x := by
    rw [he]
  exact e

lemma extend_point (h : Consistent u M) (g : G) : h.extend (point G g) = approx u M g := by
  change h.extend.hom (point G g) = h.limitHom g
  exact lifted (X:=GrpCat.of G) (P:=Hat H) (GrpCat.ofHom h.limitHom) g

end Consistent
end ProfiniteFibres
