module
public import Proofs.Clock
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
namespace Clock
variable (D : Clock)

theorem first (k : ℕ) (p : D.Space) : ((D.T ^ k) p).1 = (D.q : D.X)^k * p.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,pow_succ',mul_assoc,← ih]; rfl

theorem shift (p : D.Space) (k l : ℕ) (pos : 0 < l) (le : l+k ≤ D.n) :
    ((D.T^k) p).2 (l : ZMod D.n) = p.2 ((l+k : ℕ) : ZMod D.n) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have ne : (l : ZMod D.n) ≠ 0 := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : l < D.n),ZMod.val_zero] at hh
      omega
    rw [pow_succ',Perm.mul_apply]
    change ((D.T^k) p).2 (↑l+1) + (if (l : ZMod D.n) = 0 then D.spike _ else 0) = _
    rw [ite_eq_right ne,add_zero,← Nat.cast_succ,ih _ (by omega) (by omega),show l+1+k = l+k.succ by omega]

theorem cycle (p : D.Space) :
    ((D.T^D.n) p).1 = p.1 ∧ ((D.T^D.n) p).2 0 = p.2 0 + D.spike p.1 := by
  have h : ((D.T^D.n) p).1 = p.1 := by rw [first,period,one_mul]
  refine ⟨h,?_⟩
  have e : D.T ^ D.n = D.T * D.T ^ (D.n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by have := D.many; omega)]
  have he := D.shift p (D.n-1) 1 (by decide) (by have := D.many; omega)
  rw [show 1+(D.n-1) = D.n by have := D.many; omega,Nat.cast_one,ZMod.natCast_self] at he
  rw [e,Perm.mul_apply] at h ⊢
  change _ + (if (0 : ZMod D.n) = 0 then D.spike (D.T _).1 else 0) = _
  rw [ite_eq_left rfl,h]
  exact congrArg (· + _) (by simpa using he)

theorem no_tie (x : D.X) (l : x.val+1 < D.N) : D.digit (x+1) ≠ D.digit x := by
  unfold digit
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact l),ZMod.val_one,Nat.cast_succ]; simp

theorem distinct (x : D.X) :
    D.digit (x+1) ≠ D.digit x ∨ D.digit (x+1+1) ≠ D.digit (x+1) := by
  by_cases h : x.val+1 < D.N
  · exact .inl (D.no_tie x h)
  apply Or.inr
  apply D.no_tie
  rw [ZMod.val_add_of_le (by rw [ZMod.val_one]; exact le_of_not_gt h),ZMod.val_one]
  have := ZMod.val_lt x
  have : 1 < D.N := Fact.out
  omega

theorem different (x : D.X) :
    D.spike (x+1+1) - D.spike (x+1) ≠ D.spike (x+1) - D.spike x := by
  intro h
  have e := congrFun h (D.digit (x+1))
  simp only [Pi.sub_apply,spike,ite_true] at e
  rcases D.distinct x with ha|ha
  · rw [ite_eq_right ha.symm] at e
    split at e <;> revert e <;> decide
  rw [ite_eq_right ha] at e
  split at e <;> revert e <;> decide
end Clock
end BSStability
