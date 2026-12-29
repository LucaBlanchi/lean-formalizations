module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical

structure Clock where
  q : ℤ
  n : ℕ
  big : 2 ≤ q.natAbs
  even : Even n
  many : 4 ≤ n

namespace Clock
variable (D : Clock)

abbrev Q := D.q.natAbs
def N := D.Q ^ D.n - 1

instance nzQ : NeZero D.Q := ⟨by have := D.big; unfold Q; omega⟩
instance nzn : NeZero D.n := ⟨by have := D.many; omega⟩

theorem large : D.Q < D.N := by
  have a : 2 ≤ D.Q := D.big
  have h : D.Q ^ 2 ≤ D.Q ^ D.n := Nat.pow_le_pow_right (by omega) (by have := D.many; omega)
  unfold N; nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ D.Q ^ D.n)]

instance nzN : NeZero D.N := ⟨by have := D.large; omega⟩
instance : Fact (1 < D.N) := ⟨by have := D.large; have : 2 ≤ D.Q := D.big; omega⟩
instance : Fact (1 < D.Q) := ⟨D.big⟩

abbrev X := ZMod D.N
abbrev Box := ZMod D.n → ZMod D.Q → ZMod 3
abbrev Space := D.X × D.Box

def digit (x : D.X) : ZMod D.Q := x.val
def spike (x : D.X) (b : ZMod D.Q) : ZMod 3 := if D.digit x = b then 1 else 0

theorem period : (D.q : D.X)^D.n = 1 := by
  have e : D.q ^ D.n = ((D.Q : ℤ) ^ D.n) := by
    rcases le_total 0 D.q with h|h
    · simp [Q,abs_of_nonneg h]
    simp [Q,abs_of_nonpos h,D.even.neg_pow]
  rw [← Int.cast_pow,e,Int.cast_pow,Int.cast_natCast,← Nat.cast_pow]
  have h : D.Q^D.n = D.N + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by have : 2 ≤ D.Q := D.big; omega))).symm
  rw [h,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]

theorem cancel {x y : D.X} (h : D.q*x = D.q*y) : x = y := by
  have a : (D.q : D.X)^(D.n-1)*D.q = 1 := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := D.many; omega),D.period]
  simpa only [← mul_assoc,a,one_mul] using congrArg (fun z : D.X => (D.q:D.X)^(D.n-1)*z) h

def A : Perm D.Space where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

def T : Perm D.Space where
  toFun p := (D.q*p.1,fun i => p.2 (i+1) + if i = 0 then D.spike (D.q*p.1) else 0)
  invFun p := ((D.q : D.X)^(D.n-1)*p.1,fun i => p.2 (i-1) - if i-1 = 0 then D.spike p.1 else 0)
  left_inv := by
    intro p
    have e : (D.q : D.X)^(D.n-1)*D.q = 1 := by
      rw [← pow_succ,Nat.sub_add_cancel (by have := D.many; omega),D.period]
    simp [← mul_assoc,e]
  right_inv := by
    intro p
    have e : (D.q : D.X)*(D.q : D.X)^(D.n-1) = 1 := by
      rw [← pow_succ',Nat.sub_add_cancel (by have := D.many; omega),D.period]
    simp [← mul_assoc,e]
end Clock
end BSStability
