module

public import Proofs.Multiply

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open Module

theorem multiply_eq (A : X.Subcomplex) (α : homology K A m)
    (a : cocycles K X d) (β : homology K A (m-d)) (h : d+e ≤ m)
    (hc : cap A (representative A α) d a = β.val)
    (hd : Dualizing A (representative A α)) :
    ∃ f : Cohomology K X e →ₗ[K] Cohomology K X (d+e),
      (∀ a' : cocycles K X d, (coboundaries K X d).mkQ a' = (coboundaries K X d).mkQ a →
        ∀ (b : cocycles K X e) (u : cocycles K X (d+e)), Cup a' b u →
        f ((coboundaries K X e).mkQ b) = (coboundaries K X (d+e)).mkQ u) ∧
      finrank K f.range = finrank K (capImage A β e) := by
  let c := representative A α
  let p := (coboundaries K X (d+e)).mkQ.comp (cupLeft a e)
  let g := cap A (representative A β) e
  have hk : p.ker = g.ker := multiply_kernel A α a β h hc hd
  refine ⟨multiplication a e, ?_, ?_⟩
  · intro a' ha' b u hu
    have hu' : u = cupLeft a' e b := Subtype.ext (funext hu)
    rw [hu']
    apply (Submodule.Quotient.eq _).mpr
    have ht := (Submodule.Quotient.eq _).mp ha'
    have hz := LinearMap.mem_ker.mp (cap_kills_exacts A c (represents A α).1 d (by omega) ht)
    rw [map_sub,sub_eq_zero] at hz
    have hc' : cap A c d a' = β.val := hz.trans hc
    let l := m-(d+e)
    have hl : d+e+l=m := Nat.add_sub_of_le h
    have hh := evalCap_assoc A c a b (cupLeft a e b) (fun _ => rfl) β hc hl
    have hh' := evalCap_assoc A c a' b (cupLeft a' e b) (fun _ => rfl) β hc' hl
    apply hd (d+e) h
    rw [map_sub,sub_eq_zero]
    exact hh.trans hh'.symm
  · have hr : (multiplication a e).range = p.range := by
      rw [← LinearMap.range_comp_of_range_eq_top (multiplication a e)
        (Submodule.range_mkQ (coboundaries K X e))]
      rfl
    rw [hr]
    exact ((LinearMap.quotKerEquivRange p).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivRange g))).finrank_eq

end
end CapVolume
