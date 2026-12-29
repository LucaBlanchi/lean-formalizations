module

public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Free

/-! No absolute irreducibility assumptions are needed. On the image of
x^(p^d) − 1 the operator x gives a module over a cyclotomic field. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Polynomial Module

variable {V : Type} [AddCommGroup V] [Module ℚ V] {p d : ℕ}

lemma rank_over_root (T : Module.End ℚ V) (P : ℚ[X]) (hi : Irreducible P)
    (hz : aeval T P = 0) : P.natDegree ∣ finrank ℚ V := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let φ : AdjoinRoot P →+* Module.End ℚ V :=
    Ideal.Quotient.lift (Ideal.span {P}) (aeval T).toRingHom (by
      intro A ha
      obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp ha
      change aeval T (P*Q) = 0
      rw [map_mul,hz,zero_mul])
  let : Module (AdjoinRoot P) V := Module.compHom V φ
  have : IsScalarTower ℚ (AdjoinRoot P) V :=
    IsScalarTower.of_algebraMap_smul fun a v => by
      change (aeval T (C a)) v = a • v
      rw [aeval_C]; rfl
  rw [←AdjoinRoot.powerBasis_dim hi.ne_zero,←(AdjoinRoot.powerBasis hi.ne_zero).finrank]
  exact finrank_dvd_finrank_right ℚ (AdjoinRoot P) V

lemma cyclo_dim [Fact p.Prime] (T : Module.End ℚ V)
    (ord : T^(p^(d+1)) = 1) :
    Nat.totient (p^(d+1)) ∣ finrank ℚ (LinearMap.range (T^(p^d)-1)) := by
  let A := T^(p^d)-1
  let W := LinearMap.range A
  have stable : ∀ z ∈ W, T z ∈ W := by
    rintro _ ⟨v,rfl⟩
    refine ⟨T v,?_⟩
    exact DFunLike.congr_fun (((Commute.refl T).pow_right (p^d)).sub_right (Commute.one_right T)).eq.symm v
  let B : Module.End ℚ W := T.restrict stable
  let P := cyclotomic (p^(d+1)) ℚ
  have vanish : aeval T P * A = 0 := by
    have e := congrArg (aeval T) (cyclotomic_prime_pow_mul_X_pow_sub_one ℚ p d)
    rw [map_mul,map_sub,map_pow,aeval_X,map_one,map_sub,map_pow,aeval_X,map_one,ord,sub_self] at e
    exact e
  have lift (Q : ℚ[X]) (v : W) : ((aeval B Q) v).val = (aeval T Q) v.val := by
    induction Q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,LinearMap.add_apply,Submodule.coe_add,hf,hg]
    | monomial n a =>
      have aux (m : ℕ) : ((B^m) v).val = (T^m) v.val := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,←ih]
          rfl
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,aeval_X,aeval_X]
      change a • (((B^n) v).val) = a • ((T^n) v.val)
      rw [aux]
  rw [←natDegree_cyclotomic _ ℚ]
  refine rank_over_root B P (cyclotomic.irreducible_rat (pow_pos (Fact.out : p.Prime).pos _)) ?_
  ext v
  rw [lift]
  obtain ⟨x,hx⟩ := v.property
  rw [←hx]
  exact DFunLike.congr_fun vanish x

end NonNormalTower
