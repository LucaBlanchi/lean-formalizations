module
public import Proofs.Cut
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section
noncomputable section
namespace FiniteResidual
open Filter Topology CategoryTheory ProfiniteGrp.ProfiniteCompletion

def U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
instance : U.NeBot := Ultrafilter.neBot (Ultrafilter.of (atTop : Filter ℕ))
theorem below : U ≤ atTop := Ultrafilter.of_le _

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]

omit [Group H] [IsTopologicalGroup H] [T2Space H] in
theorem cluster (f : ℕ → H) : ∃ x, Tendsto f U (𝓝 x) := by
  obtain ⟨x,_,h⟩ := isCompact_univ.ultrafilter_le_nhds
    (Ultrafilter.map f (Ultrafilter.of atTop)) (by simp)
  exact ⟨x,h⟩

def limitHom (f : ℕ → P →* H) : P →* H where
  toFun w := (cluster (fun n => f n w)).choose
  map_mul' x y := by
    refine tendsto_nhds_unique (cluster (fun n => f n (x*y))).choose_spec ?_
    simp only [map_mul]
    exact (cluster (fun n => f n x)).choose_spec.mul (cluster (fun n => f n y)).choose_spec
  map_one' := by
    apply tendsto_nhds_unique (cluster (fun n => f n 1)).choose_spec
    simp

theorem limitHom_spec (f : ℕ → P →* H) (w : P) :
    Tendsto (fun n => f n w) U (𝓝 (limitHom f w)) := (cluster _).choose_spec

abbrev Hat (r : Bits) : ProfiniteGrp := completion (GrpCat.of (Model r))
def incl (r : Bits) : P →* Hat r := (eta (GrpCat.of (Model r))).hom.comp (q r)

def sequence (r s : Bits) (n : ℕ) := (incl s).comp (shear (exponent r s n))
def limit (r s : Bits) := limitHom (sequence r s)

set_option backward.isDefEq.respectTransparency false in
theorem kills (r s : Bits) : kernel r ≤ (limit r s).ker := by
  intro z hz
  change limit r s z = 1
  apply Subtype.ext
  funext J
  let l := QuotientGroup.mk' (J.toSubgroup : Subgroup (Model s))
  let proj := fun a : Hat s => a.val J
  have hc : Continuous proj := (continuous_apply J).comp continuous_subtype_val
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp (limitHom_spec (sequence r s) z))
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [below (eventually_ge_atTop (orderOf (l (q s X))))] with n hn
  exact finite_kills r s l hn z hz

end FiniteResidual
