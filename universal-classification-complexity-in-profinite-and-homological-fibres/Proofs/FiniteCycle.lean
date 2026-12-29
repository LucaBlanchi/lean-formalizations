module

public import Proofs.Higman
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Higman

variable {F : Type} [Group F]

lemma iter {v w : F} (h : w*v*w⁻¹=v^2) (k : ℕ) :
    MulAut.conj (w^k) v = v^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,map_mul,MulAut.mul_apply,MulAut.conj_apply w,h,map_pow,ih,
      ← pow_mul,pow_succ]

variable [Finite F]

lemma drop {v w : F} (h : w*v*w⁻¹=v^2) (hv : v ≠ 1) :
    w ≠ 1 ∧ (orderOf w).minFac < (orderOf v).minFac := by
  let p := (orderOf v).minFac
  have hp : p.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.mp hv)
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hw : w ≠ 1 := by
    rintro rfl; apply hv
    rw [pow_two,one_mul,inv_one,mul_one] at h
    exact (mul_left_cancel (show v*v = v*1 from h.symm.trans (mul_one _).symm))
  refine ⟨hw,?_⟩
  have hk : 1 ≤ 2 ^ orderOf w := Nat.one_le_pow _ _ (by decide)
  have he : v ^ (2 ^ orderOf w - 1) = 1 := by
    apply mul_right_cancel (b:=v)
    rw [← pow_succ,Nat.sub_add_cancel hk,← iter h,pow_orderOf_eq_one,map_one,one_mul]
    rfl
  have hdiv : p ∣ 2 ^ orderOf w - 1 := (Nat.minFac_dvd _).trans (orderOf_dvd_of_pow_eq_one he)
  have hm : (2:ZMod p)^orderOf w=1 := by
    have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [Nat.cast_sub hk,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_eq_zero] at hc
    exact hc
  have hn : (2:ZMod p) ≠ 0 := by
    intro hh
    rw [hh,zero_pow (orderOf_pos w).ne'] at hm
    exact zero_ne_one hm
  have hne : (2:ZMod p) ≠ 1 := by
    intro hh; apply one_ne_zero (α:=ZMod p)
    rw [one_add_one_eq_two.symm] at hh
    exact add_left_cancel (show (1:ZMod p) + 1 = 1 + 0 by simp at hh)
  have h₂ : orderOf (2:ZMod p) ≠ 1 := mt orderOf_eq_one_iff.mp hne
  have h₃ := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  have hm' := orderOf_dvd_of_pow_eq_one hm
  have h₄ := Nat.le_of_dvd (show 0 < p - 1 from Nat.sub_pos_of_lt hp.one_lt) h₃
  have h₅ := Nat.pos_of_dvd_of_pos hm' (orderOf_pos w)
  exact lt_of_le_of_lt (Nat.minFac_le_of_dvd (by omega) hm')
    (lt_of_le_of_lt h₄ (Nat.sub_lt hp.pos Nat.one_pos))

lemma collapse (f : H →* F) : f x = 1 ∧ f y = 1 ∧ f z = 1 ∧ f u = 1 := by
  have h₁ := congrArg f xy
  have h₂ := congrArg f yz
  have h₃ := congrArg f zu
  have h₄ := congrArg f ux
  simp only [map_mul,map_inv,map_pow] at h₁ h₂ h₃ h₄
  have hx : f x = 1 := by
    by_contra hn
    obtain ⟨hy,i⟩ := drop h₁ hn
    obtain ⟨hz,j⟩ := drop h₂ hy
    obtain ⟨hu,k⟩ := drop h₃ hz
    exact (lt_irrefl _) ((((drop h₄ hu).2.trans k).trans j).trans i)
  have hu : f u = 1 := by_contra fun hn => (drop h₄ hn).1 hx
  have hz : f z = 1 := by_contra fun hn => (drop h₃ hn).1 hu
  have hy : f y = 1 := by_contra fun hn => (drop h₂ hn).1 hz
  exact ⟨hx,hy,hz,hu⟩

end ProfiniteFibres.Higman
