module
public import Proofs.Readout
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
open Area Filter

theorem row_fixed {n : ℕ} (d : Grid n) (w : P) (t : Grid n) :
    (eval d w).A t = (eval 0 w).A t := by
  induction w using FreeGroup.induction_on generalizing t with
  | one => rfl
  | of b => cases b <;> simp [eval]
  | inv_of b h => rw [map_inv,map_inv,row_inv,row_inv,coords,coords,h]
  | mul u v h k => rw [map_mul,map_mul,row,row,coords,coords,h,k]

theorem vanish (r : Bits) {w : P} (h : ∀ n, mark r n w = 1) : w ∈ kernel r := by
  have hw : w ∈ D₁ := by
    obtain ⟨n,h1,h2⟩ := ((eventually_int (i w) 0).and (eventually_int (j w) 0)).exists
    have e : bar n w = 0 := (coords (pt r n) w).symm.trans (congrArg W.z (h n))
    rw [coord_mem]
    exact ⟨h1.mp (by rw [Int.cast_zero]; exact congrArg Prod.fst e),
      h2.mp (by rw [Int.cast_zero]; exact congrArg Prod.snd e)⟩
  refine ⟨one_of_quiet hw ?_,fun n => by unfold readZ;rw [h];rfl⟩
  funext v
  obtain ⟨n,e⟩ := (stabilizes hw v).exists
  rw [←e,readA,←row_fixed (pt r n)]
  change (mark r n w).A _ = _
  rw [h];rfl

theorem finite_test {V : Type} [AddCommGroup V] [Fintype V] (w : W V ℤ)
    (h : ∀ n, changeRing (Int.castRingHom (ZMod (period n))) w = 1) : w = 1 := by
  have test (x : ℤ) (e : ∀ n, (x:ZMod (period n)) = 0) : x = 0 := by
    obtain ⟨n,hn⟩ := (eventually_int x 0).exists
    exact hn.mp (by simp [e])
  apply W.ext
  · exact congrArg (fun u : W V (ZMod (period 0)) => u.z) (h 0)
  · funext t;exact test _ (fun n => congrArg (fun u => u.A t) (h n))
  · funext t;exact test _ (fun n => congrArg (fun u => u.B t) (h n))
  exact test _ (fun n => congrArg W.C (h n))

theorem finite_separation (r : Bits) : Group.ResiduallyFinite (Model r) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g ne
  obtain ⟨z,rfl⟩ := onto r g
  by_contra hno
  apply ne
  apply (QuotientGroup.eq_one_iff _).mpr
  apply vanish
  intro n
  apply finite_test
  intro k
  let f := (changeRing (Int.castRingHom (ZMod (period k)))).comp (mark r n)
  have he : kernel r ≤ f.ker := by
    intro w hw
    have h1 := second (mark r n) w hw.1
    rw [show (mark r n w).C = 0 from hw.2 n,axis_zero] at h1
    rw [MonoidHom.mem_ker,show f = _ from rfl,MonoidHom.comp_apply,h1,map_one]
  let l := QuotientGroup.lift (kernel r) f he
  exact by_contradiction fun e => hno ⟨_,inferInstance,inferInstance,l,e⟩

end FiniteResidual
