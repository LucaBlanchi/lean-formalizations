module
public import Proofs.Cosets
public import Mathlib.Tactic.IntervalCases
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
@[expose] public section
noncomputable section
namespace Cheeger.Speed
open FreeGroup (of lift_apply_of)


theorem shift (n : ℕ) (u : B) (h : n ≤ 4) :
    act (x^n) (0,u) = ((n : C),u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih (by omega)]
    have ne : (n : C) ≠ 4 := by
      have : n < 4 := by omega
      interval_cases n <;> decide
    simp [x,act,step,letter,ne,jump]

theorem follow (k : C) (u : B) : act (rep k) (0,u) = (k,u) := by
  have : k.val < 5 := ZMod.val_lt k
  rw [rep,shift _ _ (by omega),ZMod.natCast_zmod_val]

theorem generator (i : I) (u : B) : act (basis i) (0,u) = (0,of i * u) := by
  cases i with
  | none =>
    rw [basis,show x^5 = x*x^4 from pow_succ' _ 4,map_mul,Equiv.Perm.mul_apply,shift _ _ le_rfl]
    simp [x,act,step,letter,jump,show (4 : C) + 1 = 0 by decide]
  | some k =>
    rw [basis,map_mul,Equiv.Perm.mul_apply,follow,map_mul,map_inv,Equiv.Perm.mul_apply]
    apply (act (rep (k+2))).injective
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,follow]
    simp [act,y,step,jump,letter]

theorem path (w u : B) : act (embed w) (0,u) = (0,w*u) := by
  induction w using FreeGroup.induction_on generalizing u with
  | one => simp
  | of i => rw [embed,lift_apply_of,generator]
  | inv_of i ih =>
    rw [map_inv,map_inv]
    apply (act (embed (of i))).injective
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,ih,mul_inv_cancel_left]
  | mul a b ha hb => rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]

theorem inject : Function.Injective embed := by
  intro w v e
  have h := path w 1
  rw [e,path] at h
  simpa using h.symm

theorem range : embed.range = π.ker := by
  ext g
  constructor
  · rintro ⟨w,rfl⟩
    have hh := (transitions (embed w) (0,1)).2
    rw [path,zero_add] at hh
    exact congrArg Multiplicative.ofAdd hh.symm
  intro h
  obtain ⟨a,b⟩ := transitions g (0,1)
  rw [show π g = 1 from h,zero_add] at b
  refine ⟨(act g (0,1)).2,?_⟩
  simp [readState,b,rep] at a
  exact a

theorem free_kernel : Nonempty (π.ker ≃* FreeGroup (Fin 6)) := by
  let e := Fintype.equivOfCardEq (α := I) (β := Fin 6)
    (by simp [I,C,ZMod.card])
  rw [← range]
  exact ⟨(MonoidHom.ofInjective inject).symm.trans (FreeGroup.freeGroupCongr e)⟩

end Cheeger.Speed
