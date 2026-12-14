module

public import AiMath.LittlewoodPrimeOrderNecessity
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- A cyclotomic divisor of odd order in characteristic two has roots of
that exact order, so its order divides any period it divides. -/
theorem odd_cyclotomic_order_dvd {u M : ℕ} (hu : Odd u)
    (hd : (cyclotomic u (ZMod 2)) ∣ X^M-1) : u ∣ M := by
  have hnot : ¬2 ∣ u := hu.not_two_dvd_nat
  have hcast : (u:ZMod 2)≠0 := by
    intro h
    exact hnot ((CharP.cast_eq_zero_iff (ZMod 2) 2 u).mp h)
  letI : NeZero (u:ZMod 2) := ⟨hcast⟩
  let K := AlgebraicClosure (ZMod 2)
  letI : NeZero (u:K) :=
    (inferInstance : NeZero (u:ZMod 2)).of_injective (algebraMap (ZMod 2) K).injective
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K u
  have hroot : (cyclotomic u K).IsRoot z := isRoot_cyclotomic_iff.mpr hz
  have hmap := Polynomial.map_dvd (algebraMap (ZMod 2) K) hd
  simp only [map_cyclotomic,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one] at hmap
  obtain ⟨Q,hQ⟩ := hmap
  have he := congrArg (fun p : K[X] => p.eval z) hQ
  change (cyclotomic u K).eval z=0 at hroot
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_mul,hroot,zero_mul] at he
  exact (hz.pow_eq_one_iff_dvd M).mp (sub_eq_zero.mp he)

/-- For an odd number of sign coefficients, every cyclotomic order is an
odd divisor u>1 of that coefficient count, or twice such a divisor. The
proof retains multiplicities when excluding higher powers of two. -/
theorem fullSign_cyclotomic_odd_order_classification {M k : ℕ} (hM : Odd M)
    (hk : 0<k) (w : Fin M → Bool) (hd : cyclotomic k ℤ ∣ fullSignPolynomial w) :
    ∃ u : ℕ,1<u ∧ Odd u ∧ u ∣ M ∧ (k=u ∨ k=2*u) ∧ k.totient=u.totient := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a,u,hu,hku⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k≠0)
  have hu0 : 0<u := by obtain ⟨t,ht⟩ := hu; omega
  have hunot : ¬2 ∣ u := hu.not_two_dvd_nat
  have hMnot : ¬2 ∣ M := hM.not_two_dvd_nat
  have hg := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hd
  rw [map_cyclotomic_int,fullSignPolynomial_mod_two] at hg
  have hgeom : (∑ j∈Finset.range M,(X : (ZMod 2)[X])^j)*(X-1)=X^M-1 := geom_sum_mul _ _
  have hX : cyclotomic k (ZMod 2) ∣ X^M-1 := by
    rw [← hgeom]
    exact dvd_mul_of_dvd_left hg _
  have hsep : (X^M-1 : (ZMod 2)[X]).Separable := by
    simpa only [C_1] using separable_X_pow_sub_C' 2 M (1:ZMod 2) hMnot one_ne_zero
  have hunit : ¬IsUnit (cyclotomic u (ZMod 2)) := by
    intro h
    have hdeg := natDegree_eq_zero_of_isUnit h
    rw [natDegree_cyclotomic] at hdeg
    have := Nat.totient_pos.mpr hu0
    omega
  have ha : a≤1 := by
    by_contra hn
    have ha2 : 2≤a := by omega
    have hpow : cyclotomic k (ZMod 2)=cyclotomic u (ZMod 2)^(2^a-2^(a-1)) := by
      rw [hku]
      exact cyclotomic_mul_prime_pow_eq (ZMod 2) hunot (by omega)
    have he := ((hsep.of_dvd hX).squarefree)
    rw [hpow] at he
    have hexp := he.eq_zero_or_one_of_pow_of_not_isUnit hunit
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ha2
    have hb' : a=b+2 := by omega
    rw [hb',show b+2-1=b+1 by omega,pow_succ,pow_succ] at hexp
    have hpos : 0<2^b := pow_pos (by omega : 0<2) b
    omega
  have hφ : cyclotomic k (ZMod 2)=cyclotomic u (ZMod 2) := by
    rw [hku]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h | h
    · simp [h]
    · subst a
      simpa using (cyclotomic_mul_prime_pow_eq (ZMod 2) hunot (by omega : 0<1))
  have hgU : cyclotomic u (ZMod 2) ∣ ∑ j∈Finset.range M,(X : (ZMod 2)[X])^j := by rwa [hφ] at hg
  have hXu : cyclotomic u (ZMod 2) ∣ X^M-1 := by rwa [hφ] at hX
  have hu1 : 1<u := by
    by_contra hn
    have heq : u=1 := by omega
    rw [heq,cyclotomic_one] at hgU
    have hz : (∑ j∈Finset.range M,(X : (ZMod 2)[X])^j).eval 1=0 := by
      simpa only [C_1,IsRoot.def] using (dvd_iff_isRoot (a:=(1:ZMod 2))).mp hgU
    have hzero : (M:ZMod 2)=0 := by simpa using hz
    exact hMnot ((CharP.cast_eq_zero_iff (ZMod 2) 2 M).mp hzero)
  have hcases : k=u ∨ k=2*u := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h | h
    · left; simpa [h] using hku
    · right; simpa [h] using hku
  refine ⟨u,hu1,hu,odd_cyclotomic_order_dvd hu hXu,hcases,?_⟩
  rcases hcases with h | h
  · rw [h]
  · rw [h,Nat.totient_two_mul_of_odd hu]

#print axioms fullSign_cyclotomic_odd_order_classification
end AiMath.Littlewood
