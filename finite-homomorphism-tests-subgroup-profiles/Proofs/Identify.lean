module

public import Proofs.Central

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

namespace G
open scoped commutatorElement

lemma identify (ha : a ≠ 0) (hb : b ≠ 0) (hk : p < Nat.card K)
    (e : G C a ≃* G C b) :
    ∃ (c : (ZMod p)ˣ) (S : K →+ K), Function.Injective S ∧
      ∀ x, S (a*x) = ((c : ZMod p) • b) * S x := by
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp C.onto
  let f (x : K) := e (inc C a (s x))
  let t (x : K) := C.top (f x).v + (p.choose 2 : ZMod p) • ((f x).t • (b*C.top (f x).v))
  have hz (x : K) : e (z C a x) = z C b (t x) := by
    have h := congrArg e (inc_p (a := a) (s x))
    rw [hs x,map_pow,p_pow] at h
    exact h.symm
  let S : K →+ K := {
    toFun := t
    map_zero' := z_inj (C := C) (a := b) (by rw [← hz,z_zero,map_one,z_zero])
    map_add' x y := z_inj (C := C) (a := b) (by rw [← hz,← z_mul,map_mul,hz,hz,z_mul]) }
  have hi : Function.Injective S := by
    intro x y he
    apply z_inj (C := C) (a := a)
    apply e.injective
    rw [hz,hz]
    exact congrArg (z C b) he
  have zero (x : K) : (f x).t = 0 := by
    by_contra hn
    have eq (y : K) : (f x).t • (b*C.top (f y).v) = (f y).t • (b*C.top (f x).v) := by
      apply sub_eq_zero.mp
      apply z_inj (C := C) (a := b)
      change z C b (defect (f x) (f y)) = _
      rw [← comm,commutatorElement_def,z_zero]
      have h : f x * f y = f y * f x := by
        unfold f
        rw [← map_mul,← map_mul,inc_mul,inc_mul,add_comm]
      rw [h,mul_inv_cancel_right,mul_inv_cancel]
    have inj : Function.Injective (fun y => (f y).t) := by
      intro i j h
      have hh := eq i
      dsimp only at h
      rw [h,← eq j] at hh
      have htop : C.top (f i).v = C.top (f j).v :=
        mul_left_cancel₀ hb (smul_right_injective K hn hh)
      apply hi
      change t i = t j
      unfold t
      rw [htop,h]
    have le := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_zmod] at le
    exact hk.not_ge le
  have he (x : K) : S x = C.top (f x).v := by
    change t x = _
    simp [t,zero]
  let g := e (pivot C a 0)
  have hc (x) : S (a*x) = (g.t • b) * S x := by
    have h : ⁅pivot C a 0,inc C a (s x)⁆ = z C a (a*x) := by
      rw [comm]
      simp [defect,hs x]
    have hh := congrArg e h
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,hz] at hh
    change g * f x * g⁻¹ * (f x)⁻¹ = z C b (S (a*x)) at hh
    rw [← commutatorElement_def,comm] at hh
    have ht := z_inj hh
    rw [defect,zero,zero_smul,sub_zero,← he,← smul_mul_assoc] at ht
    exact ht.symm
  have hn : g.t ≠ 0 := by
    intro h
    have ht := hc 1
    rw [mul_one,h,zero_smul,zero_mul,← S.map_zero] at ht
    exact ha (hi ht)
  exact ⟨Units.mk0 g.t hn,S,hi,hc⟩

open Polynomial

lemma same_root (S : K →+ K) (hi : Function.Injective S)
    (he : ∀ x : K, S (a*x) = b * S x) :
    aeval a (minpoly (ZMod p) b) = 0 := by
  have h (P : Polynomial (ZMod p)) : S (aeval a P) = (aeval b P) * S 1 := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_mul]
    | monomial n c =>
      have e (k : ℕ) : S (a^k) = b^k * S 1 := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ',he,ih,pow_succ',mul_assoc]
      rw [← C_mul_X_pow_eq_monomial,map_mul (aeval a),map_mul (aeval b),aeval_C,aeval_C,map_pow (aeval a),map_pow (aeval b),
        aeval_X,aeval_X,← Algebra.smul_def,← Algebra.smul_def,ZMod.map_smul,e,smul_mul_assoc]
  apply hi
  rw [h,minpoly.aeval,zero_mul,map_zero]

end G
end TwoProfiles.Siblings
