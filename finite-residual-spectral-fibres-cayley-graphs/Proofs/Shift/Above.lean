module
public import Proofs.Shift.Forward

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def shared : Subgroup P := ⨅ n, ⨅ d : Grid n, (Area.eval d).ker
instance : shared.Normal := by
  constructor
  intro x hx y
  simp only [shared,Subgroup.mem_iInf,MonoidHom.mem_ker] at hx ⊢
  intro n d
  rw [map_mul,map_mul,hx,map_inv,mul_one,mul_inv_cancel]

lemma mem_shared (w : P) : w ∈ shared ↔ ∀ n, ∀ d : Grid n, Area.eval d w = 1 := by
  simp only [shared,Subgroup.mem_iInf,MonoidHom.mem_ker]

lemma below : shared ≤ D₂ := by
  intro w h
  exact (vanish (fun _ => false) (fun n => (mem_shared w).mp h n _)).1

lemma erased (f : Colour) (n : ℕ) : shared ≤ K f n := by
  intro w h
  have hw := below h
  have e : reads w 0 := by
    refine ⟨hw,fun v => Eventually.of_forall fun i => ?_⟩
    rw [(mem_shared _).mp h]
    change 0 = _
    simp [lap]
  exact ⟨hw,by rw [count,e.eq,map_zero,Int.cast_zero]⟩

lemma common_central : derivedSeries (P ⧸ shared) 2 ≤ Subgroup.center (P ⧸ shared) := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective shared)]
  rintro _ ⟨w,hw,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective shared z
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [mem_shared]
  intro n d
  rw [map_commutatorElement,second _ w hw,commutatorElement_eq_one_iff_mul_comm]
  exact (Area.central _ _).eq.symm

lemma common_rf : Group.ResiduallyFinite (P ⧸ shared) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g ne
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective shared g
  by_contra hno
  apply ne
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [mem_shared]
  intro n d
  apply finite_test
  intro k
  let m := (changeRing (Int.castRingHom (ZMod (period k)))).comp (Area.eval d)
  have he : shared ≤ m.ker := by
    intro w hw
    rw [MonoidHom.mem_ker,show m = _ from rfl,MonoidHom.comp_apply,(mem_shared _).mp hw,map_one]
  let l := QuotientGroup.lift shared m he
  exact by_contradiction fun e => hno ⟨_,inferInstance,inferInstance,l,e⟩

def forget {n : ℕ} : W (Grid n) ℤ →* W (Grid n) ℤ where
  toFun w := ⟨w.z,w.A,0,0⟩
  map_one' := rfl
  map_mul' v w := by
    change _ = times _ _
    apply W.ext
    · rfl
    · rfl
    · funext i; simp [times]
    · simp [times,cross]

lemma survives {w : P} (h : w ∉ D₂) :
    ∃ (H : Type) (_ : Group H), Finite H ∧ ∃ q : P →* H, D₂ ≤ q.ker ∧ q w ≠ 1 := by
  by_contra hno
  have quiet (n : ℕ) : forget (Area.eval (0:Grid n) w) = 1 := by
    apply finite_test
    intro k
    let m := (changeRing (Int.castRingHom (ZMod (period k)))).comp
      (forget.comp (Area.eval (0:Grid n)))
    have he : D₂ ≤ m.ker := by
      intro v hv
      have hh : forget (Area.eval (0:Grid n) v) = 1 := by rw [second _ v hv];rfl
      rw [MonoidHom.mem_ker,show m = _ from rfl,MonoidHom.comp_apply,MonoidHom.comp_apply,hh,map_one]
    exact by_contradiction fun e => hno ⟨_,inferInstance,inferInstance,m,he,e⟩
  apply h
  have hw : w ∈ D₁ := by
    obtain ⟨n,h1,h2⟩ := ((eventually_int (i w) 0).and (eventually_int (j w) 0)).exists
    have e : bar n w = 0 := (Area.coords 0 w).symm.trans (congrArg W.z (quiet n))
    rw [coord_mem]
    exact ⟨h1.mp (by rw [Int.cast_zero]; exact congrArg Prod.fst e),
      h2.mp (by rw [Int.cast_zero]; exact congrArg Prod.snd e)⟩
  apply one_of_quiet hw
  funext v
  obtain ⟨n,e⟩ := (stabilizes hw v).exists
  rw [←e]
  exact congrArg (fun r => r.A (project n v)) (quiet n)

end FiniteResidual.Shift
