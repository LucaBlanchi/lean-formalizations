module

public import Proofs.Period
public import Proofs.Target

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {Q K : Type} [Group Q] [Field K]

def shift (K : Type) [Field K] (a : Q) : Module.End K (Q → K) := Expr.trans K id a

theorem shift_pow (K : Type) [Field K] (a : Q) (n : ℕ) :
    shift K a ^ n = shift K (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    ext f g
    simp [shift,Expr.trans]
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    ext f g
    simp [shift,Expr.trans,mul_assoc]

theorem period_shift {n : ℕ} (a : Q) (h : a^n=1) : shift K a ^ n = 1 := by
  rw [shift_pow,h]
  ext f g
  simp [shift,Expr.trans]

def descend (K : Type) [Field K] (a : Q) :
    ((Q ⧸ Subgroup.zpowers a) → K) →ₗ[K] LinearMap.ker (shift K a - 1) where
  toFun f := ⟨fun x => f x, by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
    funext x
    exact congrArg f (QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers a))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_fixed [Finite Q] (a : Q) :
    Module.finrank K (LinearMap.ker (shift K a - 1)) = (Subgroup.zpowers a).index := by
  have B : Function.Bijective (descend K a) := by
    constructor
    · intro f g e
      funext y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
      exact congrArg (fun z => z.val x) e
    · intro f
      choose u hu using (QuotientGroup.mk_surjective (s := Subgroup.zpowers a))
      refine ⟨f.val ∘ u,Subtype.ext ?_⟩
      have E := f.property
      rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at E
      funext x
      have H : x⁻¹ * u x ∈ Subgroup.zpowers a := QuotientGroup.eq.mp (hu x).symm
      obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
        ((isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.mpr H)
      have h := power_inv f.val a (congrFun E) x n
      rw [hn,mul_inv_cancel_left] at h
      exact h
  let := Fintype.ofFinite (Q ⧸ Subgroup.zpowers a)
  rw [← (LinearEquiv.ofBijective _ B).finrank_eq,Module.finrank_pi]
  exact Nat.card_eq_fintype_card.symm

variable {p m : ℕ} [hp : Fact p.Prime]

theorem high_index (x : G p m) (h : x^(p^m)=1) :
    p^m ∣ (Subgroup.zpowers x).index := by
  have H := (Subgroup.zpowers x).index_mul_card
  rw [Nat.card_eq_fintype_card,Fintype.card_zpowers,Nat.card_eq_fintype_card,card_G] at H
  apply Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos m)
  rw [← H]
  exact Nat.mul_dvd_mul_left _ (orderOf_dvd_of_pow_eq_one h)

theorem shift_dvd [Finite Q] (σ : Q →* G p m) (hs : Function.Surjective σ) (x : Q)
    (h : (σ x)^(p^m)=1) : p^m ∣ Module.finrank K (LinearMap.ker (shift K x-1)) := by
  rw [shift_fixed]
  have e := high_index (σ x) h
  rw [← Subgroup.index_comap_of_surjective _ hs] at e
  exact e.trans (Subgroup.index_dvd_of_le (Subgroup.zpowers_le.mpr
    (show σ x ∈ Subgroup.zpowers (σ x) from Subgroup.mem_zpowers _)))

end PadicBetti.Covers
