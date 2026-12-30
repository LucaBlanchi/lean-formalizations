module

public import Proofs.Geo.Gauge

/-! Agreement with the minimum p-adic norm of lifts, and monotonicity under reduction. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma charge_pow {x i : ℕ} (u : i < b) (d : p^i ∣ x) (q : ¬ p^(i+1) ∣ x) :
    charge p b x = p^(b-1-i) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [charge,ite_eq_right (fun e => q ((pow_dvd_pow _ (by omega : i+1 ≤ b+1)).trans e)),
      Nat.add_sub_cancel]
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|e
    · rw [(charge_zero _ _ _).mpr d,mul_zero,Nat.sub_self,pow_zero,max_eq_left (by omega)]
    rw [ih e,show b-i = b-1-i+1 by omega,pow_succ',max_eq_right]
    exact Nat.one_le_of_lt (by have := (Fact.out : p.Prime).pos;positivity)

lemma minimum_lift (hb : 0 < b) (x : ZMod (p^b)) :
    IsLeast {q : ℝ | ∃ y : ℤ_[p], PadicInt.toZModPow b y = x ∧ ‖y‖ = q}
      ((price p b x : ℝ) / (p:ℝ)^(b-1)) := by
  by_cases e : x = 0
  · have t : price p b 0 = 0 := (quotientFee p b).zero
    rw [e,t,Nat.cast_zero,zero_div]
    exact ⟨⟨0,map_zero _,norm_zero⟩,fun _ ⟨y,_,f⟩ => f ▸ norm_nonneg _⟩
  let i := padicValNat p x.val
  have v : x.val ≠ 0 := by simpa using e
  have d : p^i ∣ x.val := (padicValNat_dvd_iff_le v).mpr le_rfl
  have q : ¬p^(i+1) ∣ x.val := pow_succ_padicValNat_not_dvd v
  have u : i < b := by
    by_contra! h
    apply e
    rw [←ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr ((pow_dvd_pow _ h).trans d)
  have hp := (Fact.out : p.Prime).pos
  have j : ((price p b x : ℝ) / (p:ℝ)^(b-1)) = (p:ℝ)^(-(i:ℤ)) := by
    rw [price,charge_pow u d q,Nat.cast_pow,zpow_neg,zpow_natCast]
    field_simp
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have l (y : ℤ_[p]) (hy : PadicInt.toZModPow b y = x) : ‖y‖ = (p:ℝ)^(-(i:ℤ)) := by
    have r (m : ℕ) (h : m ≤ b) : ‖y‖ ≤ (p:ℝ)^(-(m:ℤ)) ↔ p^m ∣ x.val := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,RingHom.mem_ker,
        ←PadicInt.zmod_cast_comp_toZModPow _ _ h,RingHom.comp_apply,hy,lower_digits _ _ _ h]
    refine le_antisymm ((r i u.le).mpr d) (not_lt.mp ?_)
    rw [PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one,show -(i:ℤ)-1 = -((i+1:ℕ):ℤ) by omega,
      r (i+1) u]
    exact q
  rw [j]
  have z : PadicInt.toZModPow b (x.val:ℤ_[p]) = x := by rw [map_natCast,ZMod.natCast_zmod_val]
  exact ⟨⟨_,z,l _ z⟩,fun _ ⟨y,h,f⟩ => (l y h).symm.le.trans_eq f⟩

end CyclicBar.Geo
