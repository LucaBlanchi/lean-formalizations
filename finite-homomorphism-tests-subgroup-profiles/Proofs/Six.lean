module

public import Proofs.CutRoot

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

namespace Cut
open Finset Polynomial
lemma geom (n : ℕ) : ∑ i ∈ range n, 2^i < 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

lemma growth (h : 6 ≤ n) : 6*n + 2^(n-2) < 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2 = n-2+1 by omega,pow_succ,pow_succ]
    omega

lemma six [Finite K] (hn : 6 ≤ n) (h : finrank F K = n) :
    6*n < Nat.card (Degree 2 n K) := by
  let g (i : ℕ) := Nat.card (Degree 2 i K)
  have he : ∑ i ∈ n.divisors, g i = 2^n := count_divisors h n (by omega) (dvd_refl _)
  rw [← add_sum_erase _ g (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)] at he
  have ha (d) (hd : d ∈ n.divisors.erase n) : g d ≤ 2^d ∧ d < n-2 := by
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have e := (Nat.mem_divisors.mp hd).1
    have hd' := Nat.pos_of_mem_divisors hd
    constructor
    · have hself : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hd'.ne'⟩
      exact (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hself).trans_eq
        (count_divisors h d hd' e)
    · obtain ⟨m,hm⟩ := e
      have hm' : 2 ≤ m := by
        by_contra! hlt
        interval_cases m <;> simp_all
      have le := Nat.mul_le_mul_left d hm'
      omega
  have le : ∑ i ∈ n.divisors.erase n, g i < 2^(n-2) := by
    refine lt_of_le_of_lt ?_ (geom (n-2))
    exact (sum_le_sum (fun i hi => (ha i hi).1)).trans
      (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (ha i hi).2) (by intros; exact Nat.zero_le _))
  change 6*n < g n
  have := growth hn
  omega

lemma avoid [Finite K] (hn : 6 ≤ n) (h : finrank F K = n) (b : K) :
    ∃ x : Degree 2 n K, ∀ d : Pair, minpoly F x.val ≠ minpoly F (transform b d) := by
  by_contra! hh
  choose f hf using hh
  have bound (d : Pair) : Nat.card {x : Degree 2 n K // f x = d} ≤ n := by
    let P := minpoly F (transform b d)
    let g (x : {x : Degree 2 n K // f x = d}) : P.rootSet K :=
      ⟨x.val.val,mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        by unfold P; rw [← show minpoly F x.val.val = minpoly F (transform b d) from
          (hf x.val).trans (congrArg (fun d => minpoly F (transform b d)) x.property),minpoly.aeval]⟩⟩
    have hi : Function.Injective g := fun x y he => Subtype.ext (Subtype.ext
      (congrArg (fun z : P.rootSet K => z.val) he))
    refine (Nat.card_le_card_of_injective _ hi).trans ?_
    rw [Nat.card_coe_set_eq]
    exact (ncard_rootSet_le _ _).trans ((minpoly.natDegree_le _).trans_eq h)
  apply (six hn h).not_ge
  rw [card_sum f]
  refine (sum_le_sum (s := univ) (fun i _ => bound i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,pair_card]

end Cut
end TwoProfiles.Planes
