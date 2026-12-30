module

public import Proofs.Slice
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

abbrev powers (A : Type) [CommGroup A] (m : ℕ) := (powMonoidHom (α:=A) m).range

lemma power_uniform : Tower.Uniform (powers A m) := by
  rintro f x ⟨y,rfl⟩
  exact ⟨f y,(map_pow f _ _).symm⟩

lemma power_le (h : m ∣ n) : powers A n ≤ powers A m := by
  obtain ⟨k,rfl⟩ := h
  rintro _ ⟨a,rfl⟩
  exact ⟨a^k,by rw [powMonoidHom_apply,powMonoidHom_apply,← pow_mul,Nat.mul_comm]⟩

variable [IsMulTorsionFree A] (h : Localized j)
include h
lemma inj_mod {k : ℕ} (hk : k ∣ q) :
    Function.Injective (fun x : A ⧸ powers A m => x^k) := by
  intro x y he
  apply div_eq_one.mp
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (x/y)
  rw [← ha]
  have hw : (QuotientGroup.mk a : A ⧸ powers A m) ^ k = 1 := by
    rw [ha,div_pow]; exact div_eq_one.mpr he
  have hw' : a^k ∈ powers A m := (QuotientGroup.eq_one_iff _).mp
    ((map_pow (QuotientGroup.mk' _) _ _).trans hw)
  obtain ⟨b,hb⟩ := hw'
  obtain ⟨c,hc⟩ := h.roots b
  obtain ⟨d,hd⟩ := hk
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨c^d,?_⟩
  apply pow_left_injective (ne_zero_of_dvd_ne_zero q_ne (show k ∣ q from ⟨_,hd⟩))
  change ((c^d)^m)^k = a^k
  rw [← pow_mul,← pow_mul,Nat.mul_comm _ k,← mul_assoc,Nat.mul_comm d k,← hd,pow_mul,show c^q=b from hc]; exact hb

lemma finite_mod (hm : m ≠ 0) : (powers A m).FiniteIndex := by
  let p := QuotientGroup.mk' (powers A m)
  let g := p.comp j
  have := fp_four
  have := generated RankFour
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg RankFour hm
  let r := QuotientGroup.lift (powers RankFour m) g.rangeRestrict (by
    rintro _ ⟨x,rfl⟩
    apply Subtype.ext
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨j x,(map_pow j _ _).symm⟩)
  have : Finite g.range := Finite.of_surjective r (by
    rintro ⟨_,a,rfl⟩; exact ⟨QuotientGroup.mk a,rfl⟩)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective g.range.subtype
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k,b,hb⟩ := h.clear a
  have hi : Function.Injective (fun x : A ⧸ powers A m => x^(q^k)) := by
    clear hb
    induction k with
    | zero => simp; exact Function.injective_id
    | succ k ih =>
      intro x y he
      change x^(q^(k+1)) = y^(q^(k+1)) at he
      rw [pow_succ q k,pow_mul x (q^k) q,pow_mul y (q^k) q] at he
      exact ih (inj_mod h (dvd_refl q) he)
  have hi' : Function.Injective (fun x : g.range => x^(q^k)) :=
    fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi' (g.rangeRestrict b)
  refine ⟨u,hi ?_⟩
  change u.val^(q^k) = p a^(q^k)
  rw [← map_pow,hb]
  exact congrArg Subtype.val hu

end ProfiniteFibres.Ordinary
