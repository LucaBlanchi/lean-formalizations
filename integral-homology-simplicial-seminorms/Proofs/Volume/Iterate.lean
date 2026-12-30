module
public import Proofs.Volume.Cyclic

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Multiplicative SemidirectProduct
variable {v : F → F → F → ℝ}

lemma along (P : Multiplicative ℤ → Prop) (h : P 1)
    (e : ∀ i, P (ofAdd 1 * i) ↔ P i) : ∀ i, P i := by
  intro i
  change P (ofAdd i.toAdd)
  induction i.toAdd using Int.induction_on with
  | zero => exact h
  | succ n ih =>
    rw [add_comm]
    exact (e _).mpr ih
  | pred n ih =>
    apply (e _).mp
    rw [← ofAdd_add,show (1:ℤ)+(-(n:ℤ)-1) = -n by ring]
    exact ih

@[simp] lemma act_one : act (ofAdd (1:ℤ)) = φ := zpow_one _

lemma iter (i : Multiplicative ℤ) (x : F) (z : ℝ) :
    (step v ^ i.toAdd) (x,z) = (act i x,z + Q v i x) := by
  suffices hh : ∀ j : Multiplicative ℤ, ∃ w : ℝ, ∀ t : ℝ,
      (step v ^ j.toAdd) (x,t) = (act j x,t+w) by
    obtain ⟨w,hw⟩ := hh i
    simp [Q,hw]
  refine along _ ⟨0,by simp⟩ ?_
  intro j
  simp only [toAdd_mul,toAdd_ofAdd,zpow_add,zpow_one,map_mul,act_one,MulAut.mul_apply,
    Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w - q v (act j x),?_⟩
    intro t
    have e := congrArg (step v).symm (hw t)
    rw [Equiv.symm_apply_apply] at e
    simpa [step,add_sub_assoc] using e
  rintro ⟨w,hw⟩
  exact ⟨w + q v (act j x),by intro t;rw [hw];simp [step,add_assoc]⟩

@[simp] lemma Q_base (x : F) : Q v 1 x = 0 := by simp [Q]
@[simp] lemma Q_at_one (x : F) : Q v (ofAdd 1) x = q v x := by simp [Q,step]

lemma Q_add (i j : Multiplicative ℤ) (x : F) :
    Q v (i*j) x = Q v j x + Q v i (act j x) := by
  rw [Q,toAdd_mul,zpow_add,Equiv.Perm.mul_apply,iter,iter,zero_add]

lemma act_c (i : Multiplicative ℤ) : act i c = c := by
  refine along (fun j => act j c = c) (by simp) ?_ i
  intro j
  rw [map_mul,MulAut.mul_apply,act_one]
  conv => lhs;rhs;rw [← φc]
  exact φ.injective.eq_iff

lemma Q_c (i : Multiplicative ℤ) : Q v i c = i.toAdd * q v c := by
  refine along (fun j => Q v j c = j.toAdd * q v c) (by simp) ?_ i
  intro j
  simp only [Q_add,act_c,Q_at_one,toAdd_mul,toAdd_ofAdd,Int.cast_add,Int.cast_one,add_mul,one_mul]
  rw [add_comm (q v c),add_left_inj]

lemma Q_unit (i : Multiplicative ℤ) : Q v i 1 = 0 := by
  refine along (fun j => Q v j 1 = 0) (by simp) ?_ i
  intro j; simp [Q_add,q]

lemma Q_mul (hv : Form v) (hφ : ∀ x y z, v (φ x) (φ y) (φ z) = v x y z)
    (x y : F) (i : Multiplicative ℤ) :
    Q v i (x*y) = Q v i x + Q v i y + prim v (act i x) (act i y) - prim v x y := by
  refine along (fun j => Q v j (x*y) = Q v j x + Q v j y + prim v (act j x) (act j y) -
    prim v x y) (by simp) ?_ i
  intro j
  rw [Q_add,Q_add (x:=x),Q_add (x:=y)]
  simp only [Q_at_one,map_mul,MulAut.mul_apply,act_one,q_add hv hφ]
  constructor <;> intro h <;> linarith

end ZeroSeminorm.Vol
