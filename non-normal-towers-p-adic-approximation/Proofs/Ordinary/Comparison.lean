module
public import Proofs.Ordinary.Reverse
public import Proofs.Ordinary.Forward

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]
variable {K : Subgroup (GroupAt p)} {c d : cycles K R} {s t : Cells2 K R}

lemma comparison [Fact p.Prime] (K : Subgroup (GroupAt p)) (R : Type) [CommRing R] :
    Nonempty (H2 K R ≃ₗ[R] Cells2 K R) := by
  choose t ht using (forward (K:=K) (R:=R))
  have sub (a b) : t (a-b) = t a - t b := (ht _).unique ((ht a).sub (ht b))
  have sm (r : R) a : t (r • a) = r • t a := (ht _).unique ((ht a).scale r)
  have neg (a) : t (-a) = -t a := by
    have e : t 0 = 0 := (ht 0).zero (Submodule.zero_mem _)
    simpa only [zero_sub,e] using sub 0 a
  let L : cycles K R →ₗ[R] Cells2 K R := {
    toFun := t
    map_add' := fun a b => by rw [← sub_neg_eq_add,sub,neg,sub_neg_eq_add]
    map_smul' := sm }
  have hk : LinearMap.ker L = LinearMap.range (cob K R) := by
    ext a
    exact ⟨(ht a).coboundary,(ht a).zero⟩
  have hs : Surjective L := by
    intro s
    obtain ⟨c,hc⟩ := lift_cells s
    exact ⟨c,(ht c).unique hc⟩
  unfold H2
  rw [← hk]
  exact ⟨L.quotKerEquivOfSurjective hs⟩

end NonNormalTower.Ordinary
