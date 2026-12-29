module

public import Proofs.Pump
public import Proofs.Stock
import Mathlib.Tactic.Ring

/-! The second quiet cut transfers an arbitrary fixed gap through a later
monic evaluation, with no numerical estimate on the size of the constant. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter

lemma retain {P : ℤ[X]} (hp : P.Monic) (hd : 0 < P.natDegree)
    {s C n : ℕ} (hn : 2 ≤ n) (hu : n ≤ tower s) (h0 : P.coeff 0 = (n:ℤ))
    (hcost : s+C+fee C < length n) :
    ∀ᶠ t : ℕ in atTop, t+C < length (input P t) := by
  by_contra e
  have hf : ∃ᶠ t : ℕ in atTop, length (input P t) ≤ t+C := by
    rw [frequently_atTop]; simpa using e
  obtain ⟨L,hL⟩ := eventually_atTop.mp (poly_bounds hp hd)
  obtain ⟨t,_,_,a,_,_,ht,_,_,ha,ea,_,_,_,_,_,d,c,hcd,hct,hl,hq,⟨k,pk⟩,hx,he,tl⟩ :=
    aligned_family (L+s) hd hf ((poly_bounds hp hd).mono fun _ hb => hb.2)
  have hc : c ≤ t+C := by omega
  have mid : n < a c := (hu.trans (tower_mono (by omega : s ≤ L+s))).trans_lt he
  have le : a c ≤ tower t := ((le_high le_rfl).trans (ha.size hc)).trans (tower_mono hct)
  have dk : a c ∣ tower t := by
    rw [pk,tower] at le ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  have hm : a (t+C) % a c = n := by
    have ep : (a (t+C):ℤ) = P.eval (tower t:ℤ) := by
      rw [ea,input,Int.toNat_of_nonneg (hL t (by omega)).1.le]
    have eq : P.eval (tower t:ℤ) =
        (n:ℤ) + (tower t:ℤ)*P.divX.eval (tower t:ℤ) := by
      conv_lhs => rw [← X_mul_divX_add P]
      rw [eval_add,eval_mul,eval_C,eval_X,h0,add_comm]
    apply Nat.cast_injective (R:=ℤ)
    rw [Int.natCast_emod,ep,eq]
    obtain ⟨x,hx⟩ := dk
    rw [show (tower t:ℤ) = (a c:ℤ) * x by exact_mod_cast hx,mul_assoc,
        Int.add_mul_emod_self_left,←Int.natCast_emod,Nat.mod_eq_of_lt mid]
  have := cost_of_constant ha tl hq hcd hc hx hn hu hm
  omega

lemma reject {P : ℤ[X]} (hp : P.Monic) (hd : 0 < P.natDegree)
    (fail : ¬ Pos P) (B : ℕ) :
    ∀ᶠ t : ℕ in atTop, t+B < length (input P t) := by
  by_contra e
  have hf : ∃ᶠ t : ℕ in atTop, length (input P t) ≤ t+B := by
    rw [frequently_atTop]; simpa using e
  exact fail (pump hp hd B hf).1

lemma climb_lead (x v : ℤ) {L : ℕ} (hl : 0 < L) {W : ℤ[X]} (hw : W.Monic) :
    (climb x v L W).Monic ∧ (climb x v L W).natDegree = L*2+W.natDegree := by
  have h : (C x + C v * X^L).natDegree < ((X^L:ℤ[X])^2).natDegree := by
    rw [natDegree_pow,natDegree_pow,natDegree_X,mul_one]
    have hh := natDegree_add_le (C x) (C v * X^L)
    have h' : (C v * X^L).natDegree ≤ (C v).natDegree+(X^L : ℤ[X]).natDegree := natDegree_mul_le
    rw [natDegree_C] at hh
    rw [natDegree_C,natDegree_pow,natDegree_X] at h'
    omega
  have mon : (C x + C v * X^L + (X^L:ℤ[X])^2).Monic :=
    ((monic_X.pow _).pow _).add_of_right (degree_lt_degree h)
  refine ⟨mon.mul hw,?_⟩
  rw [climb,natDegree_mul mon.ne_zero hw.ne_zero,natDegree_add_eq_right_of_natDegree_lt h,
      natDegree_pow,natDegree_pow,natDegree_X]; ring

lemma climb_zero (x v : ℤ) {L : ℕ} (hl : 0 < L) {W : ℤ[X]} (hw : W.coeff 0 = 1) :
    (climb x v L W).coeff 0 = x := by
  simp [coeff_zero_eq_eval_zero] at hw
  simp [climb,coeff_zero_eq_eval_zero,zero_pow hl.ne',hw]

end PolyPowers
