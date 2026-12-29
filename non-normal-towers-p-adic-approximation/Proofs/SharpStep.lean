module

public import Proofs.Lift

/-! Exact first digit of the torsion increment. At p=3 the cubic term
contributes to this digit precisely at the first step. -/
@[expose] public noncomputable section

namespace NonNormalTower

lemma binomial4 (m z : ℕ) :
    ∃ r : ℕ, (1+z)^m = 1 + m*z + m.choose 2*z^2 + m.choose 3*z^3 + z^4*r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨m.choose 3+(1+z)*r, ?_⟩
    rw [pow_succ, hr, Nat.choose_succ_succ m 2,Nat.choose_succ_succ m 1,Nat.choose_one_right]
    ring

variable {p : ℕ} [hp : Fact p.Prime]

def firstDepth (p : ℕ) := loss p + 1

def slope (p : ℕ) := 1+p^firstDepth p

def sharpUnit (p k : ℕ) := (slope p^(p^k)-1)/p^(firstDepth p+k)

lemma sharp_lift (k u : ℕ) (hu : u ≡ 1 [MOD p]) :
    ∃ a : ℕ, ¬p ∣ a ∧
      (1+p^(firstDepth p+k)*u)^p = 1+p^(firstDepth p+k+1)*(u+p^(k+1)*a) := by
  have one : (u : ZMod p) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
  by_cases e : p = 2
  · subst p
    refine ⟨u^2,?_,?_⟩
    · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_pow,one,one_pow]
      exact one_ne_zero
    · simp only [firstDepth,loss,ite_true,pow_add]
      ring
  have eq : firstDepth p = 1 := by simp [firstDepth,loss,e]
  rw [eq]
  by_cases e3 : p = 3
  · subst p
    refine ⟨u^2 + 3^k*u^3,?_,?_⟩
    · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
        Nat.cast_pow,one]
      cases k with
      | zero => rw [pow_zero,one_pow,one_pow,one_mul,←Nat.cast_one (R:=ZMod 3),←Nat.cast_add,ZMod.natCast_eq_zero_iff]; decide
      | succ k => rw [ZMod.natCast_self,pow_succ 0 k,mul_zero,zero_mul,add_zero,one_pow]; exact one_ne_zero
    · simp only [pow_add]
      ring
  have hp2 := hp.out.two_le
  obtain ⟨c,hc⟩ := hp.out.dvd_choose_self (k:=2) (by decide) (by omega)
  obtain ⟨b,hb⟩ := hp.out.dvd_choose_self (k:=3) (by decide) (by omega)
  have hc' : ¬ p ∣ c := by
    have hc2 := Nat.choose_succ_right_eq p 1
    rw [Nat.choose_one_right,hc,mul_assoc] at hc2
    have eqc := Nat.eq_of_mul_eq_mul_left hp.out.pos hc2
    exact fun dv => by have := Nat.le_of_dvd (show 0 < c by omega) dv;omega
  obtain ⟨r,hr⟩ := binomial4 p (p^(1+k)*u)
  refine ⟨c*u^2 + p*(p^k*b*u^3 + p^(2*k)*u^4*r),?_,?_⟩
  · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,one,
      ZMod.natCast_self,zero_mul,add_zero,one_pow,mul_one,ZMod.natCast_eq_zero_iff]
    exact hc'
  · rw [hr,hc,hb,mul_comm 2 k,pow_mul]
    simp only [pow_add]
    ring

end NonNormalTower
