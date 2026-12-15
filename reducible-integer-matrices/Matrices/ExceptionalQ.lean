module

public import Matrices.ExceptionalCritical
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Matrices.ExceptionalPowerPrefix
public import Matrices.SieveHalfGoodReduction
public import Matrices.ExceptionalModular
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Matrices

open Polynomial

variable {K : Type*} [Field K] {n : ℕ} {g : K[X]}

lemma exceptional_derivative_degree (hm : g.Monic) (hd : g.natDegree = n)
    (hn : (n:K) ≠ 0) :
    (derivative g).natDegree = n-1 ∧ (derivative g).leadingCoeff = n := by
  have hp : 1 ≤ n := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  have hc : (derivative g).coeff (n-1) = n := by
    rw [coeff_derivative, Nat.sub_add_cancel hp, ← hd, ← leadingCoeff, hm.leadingCoeff, one_mul, hd, ← Nat.cast_add_one, Nat.sub_add_cancel hp]
  have he : (derivative g).natDegree = n-1 :=
    le_antisymm ((natDegree_derivative_le g).trans_eq (by rw [hd]))
      (le_natDegree_of_ne_zero (hc.trans_ne hn))
  exact ⟨he,by rw [leadingCoeff, he, hc]⟩

/-- Product over the critical points, including multiplicities. -/
theorem exceptionalCritical_roots (hm : g.Monic) (hd : g.natDegree = n)
    (hn : (n:K) ≠ 0) (hs : g.derivative.Splits) :
    exceptionalCritical n g = C ((n:K)^n) *
      (g.derivative.roots.map (fun x => X + C (g.eval x))).prod := by
  let G := g.map (C : K →+* K[X]) + C X
  have hg : G.natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (natDegree_map_le.trans hd.le) (by simp))
  obtain ⟨hu,hv⟩ := exceptional_derivative_degree hm hd hn
  let s := g.derivative.roots.map (C : K →+* K[X])
  have hc : s.card = n-1 := by rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, hu]
  have hf : (derivative g).map C = C (C (n:K)) * (s.map (fun x => X - C x)).prod := by
    conv_lhs => rw [hs.eq_prod_roots]
    simp only [s, Polynomial.map_mul, Polynomial.map_C, hv, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X]
  rw [exceptionalCritical, hf, resultant_C_mul_left, ← map_pow, ← hc,
    exceptional_multiset_resultant s G n hg]
  simp only [G, s, Multiset.map_map, Function.comp_def, eval_add, eval_map_apply, eval_C,
    add_comm X]

theorem exceptionalCritical_degree (hm : g.Monic) (hd : g.natDegree = n)
    (hn : (n:K) ≠ 0) (hs : g.derivative.Splits) :
    (exceptionalCritical n g).natDegree = n-1 ∧
      (exceptionalCritical n g).leadingCoeff = (n:K)^n := by
  let s := g.derivative.roots.map (fun x => -g.eval x)
  have he : exceptionalCritical n g = C ((n:K)^n) * (s.map (fun x => X - C x)).prod := by
    rw [exceptionalCritical_roots hm hd hn hs]
    simp [s]
  have hmon := monic_multiset_prod_of_monic s (fun x => X - C x) (fun x _ => monic_X_sub_C x)
  rw [he, natDegree_C_mul (pow_ne_zero _ hn), natDegree_multiset_prod_X_sub_C_eq_card,
    leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  refine ⟨?_,rfl⟩
  rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, (exceptional_derivative_degree hm hd hn).1]

end Matrices

namespace Matrices
open Polynomial

variable {K : Type*} [Field K]

theorem exceptional_repeated [DecidableEq K] (f : K[X]) (hf : derivative f ≠ 0) :
    f.roots - f.roots.dedup ≤ f.derivative.roots := by
  apply Multiset.le_iff_count.mpr
  intro x
  rw [Multiset.count_sub, Multiset.count_dedup]
  split
  · rw [count_roots, count_roots]
    exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x hf
  · rename_i h
    rw [Multiset.count_eq_zero_of_notMem h]
    simp

/-- A deficiency of k distinct roots forces multiplicity at least k in
the discriminant of the pencil. This works over any splitting field. -/
theorem exceptional_critical_drop [DecidableEq K] {n : ℕ} {g : K[X]} (hm : g.Monic)
    (hd : g.natDegree = n) (hn : (n:K) ≠ 0) (hs : g.derivative.Splits)
    (a : K) :
    (X-C a)^((g+C a).roots.card - (g+C a).roots.toFinset.card) ∣ exceptionalCritical n g := by
  let f := g + C a
  let t := f.roots - f.roots.dedup
  have he : f.derivative = g.derivative := by simp [f]
  have hD : f.derivative ≠ 0 := by
    intro hz
    have hc := (exceptional_derivative_degree hm hd hn).2
    rw [← he, hz, leadingCoeff_zero] at hc
    exact hn hc.symm
  have ht : t ≤ g.derivative.roots := by rw [← he]; exact exceptional_repeated f hD
  have hh : t.map (fun x => X + C (g.eval x)) = t.map (Function.const K (X - C a)) := by
    refine Multiset.map_congr rfl ?_
    intro x hx
    have hx' : x ∈ f.roots := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
    have hv := (mem_roots (show f ≠ 0 from fun e => hD (by rw [e, derivative_zero]))).mp hx'
    rw [IsRoot, show f = g + C a from rfl, eval_add, eval_C] at hv
    rw [eq_neg_of_add_eq_zero_left hv, map_neg, ← sub_eq_add_neg]
    rfl
  rw [exceptionalCritical_roots hm hd hn hs]
  apply dvd_mul_of_dvd_right
  have h := Multiset.prod_dvd_prod_of_le
    (Multiset.map_le_map (f := fun x => X + C (g.eval x)) ht)
  rw [hh, Multiset.map_const, Multiset.prod_replicate, Multiset.card_sub (Multiset.dedup_le _)] at h
  exact h

end Matrices

namespace Matrices

open Polynomial Finset

lemma exceptional_vertical {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {g : K[X]}
    (hm : g.Monic) (hd : g.natDegree = n) (hn : (n:K) ≠ 0)
    (a : K) (x : Fin n → K) (he : g + C a = exceptionalRootProduct x) :
    (X-C a)^(n - Nat.card (Set.range x)) ∣ exceptionalCritical n g := by
  classical
  have hh := exceptional_critical_drop hm hd hn (IsAlgClosed.splits _) a
  have hr : (g+C a).roots = univ.val.map x := by
    rw [he, ← roots_multiset_prod_X_sub_C (univ.val.map x), Multiset.map_map]
    rfl
  have hs : ((univ.val.map x).toFinset : Set K) = Set.range x := by
    ext z
    simp [Set.mem_range]
  rw [hr] at hh
  rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simpa only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] using hh

theorem exceptional_vertical_dvd {p : ℕ} (K : Type*) [Field K] [CharP K p]
    (P : ℤ[X]) (h : 0 < P.natDegree) (a : ℤ)
    (hd : (X-C (a:K))^2 ∣ P.map (Int.castRingHom K)) :
    (p:ℤ) ∣ P.eval a ∧ (p:ℤ) ∣ sieveResultant P := by
  let f := Int.castRingHom K
  have hv : (P.map f).IsRoot (a:K) ∧ (P.map f).derivative.IsRoot (a:K) := by
    by_cases hz : P.map f = 0
    · simp [hz]
    exact (one_lt_rootMultiplicity_iff_isRoot hz).mp ((le_rootMultiplicity_iff hz).mpr hd)
  obtain ⟨hy0,hy'⟩ := hv
  rw [IsRoot] at hy0 hy'
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P)
    le_rfl le_rfl (Or.inl h.ne')
  have h' := congrArg (fun Q => eval (a:K) (Q.map f)) he
  change eval (a:K) ((P * U + derivative P * V).map f) =
    eval (a:K) ((C (sieveResultant P)).map f) at h'
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    eval_add, eval_mul, eval_mul, eval_C, ← derivative_map, hy0, hy', zero_mul,
    zero_mul, zero_add] at h'
  refine ⟨(CharP.intCast_eq_zero_iff K p _).mp ?_,(CharP.intCast_eq_zero_iff K p _).mp h'.symm⟩
  change f (P.eval a) = 0
  rw [← eval_map_apply]
  exact hy0

end Matrices

namespace Matrices

open NumberField Module Polynomial MulAction

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptionalCritical_int {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) :
    (exceptionalCritical n g).natDegree = n-1 ∧
    (exceptionalCritical n g).leadingCoeff = (n:ℤ)^n := by
  let ψ := Int.castRingHom ℂ
  have hi : Function.Injective ψ := Int.cast_injective
  obtain ⟨hu,hv⟩ := exceptionalCritical_degree (hm.map ψ) ((hm.natDegree_map ψ).trans hd)
    (by exact_mod_cast hn.ne') (IsAlgClosed.splits _)
  rw [← exceptionalCritical_map, natDegree_map_eq_of_injective hi] at hu
  rw [← exceptionalCritical_map, leadingCoeff_map_of_injective hi] at hv
  refine ⟨hu,hi ?_⟩
  rw [map_pow, map_natCast, hv]

theorem exceptional_prime_dvd_Q {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hl : n < p)
    (g : ℤ[X]) (hm : g.Monic) (hd : g.natDegree = n) (a : ℤ)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : (g+C a).map (algebraMap ℤ ℚ) = f)
    (hprim : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    (hproper : (exceptionalAction (AdjoinRoot f) f.SplittingField).range ≠ ⊤)
    (hRam : p ∣ (discr (AdjoinRoot f)).natAbs) :
    (p:ℤ) ∣ (exceptionalCritical n g).eval a ∧
      (p:ℤ) ∣ sieveResultant (exceptionalCritical n g) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd]; omega
  have hm' : (g + C a).Monic := hm.add_of_left (degree_lt_degree hc)
  have hd' : (g + C a).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt hc).trans hd
  have hf : f.natDegree = n := by rw [← he, hm'.natDegree_map, hd']
  have hh := (exceptional_root_tame f hprim hproper hp (hf.trans_lt hl) hRam).1
  obtain ⟨x,hx,hb⟩ := exceptional_modular hl _ hm' hd' f he
  rw [Polynomial.map_add, Polynomial.map_C] at hx
  have hz : (n:K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hl
  have hdv := exceptional_vertical (hm.map (Int.castRingHom K))
    ((hm.natDegree_map _).trans hd) hz _ x hx
  have hdeg := (exceptionalCritical_int (by omega) g hm hd).1
  apply exceptional_vertical_dvd K _ (by omega)
  rw [exceptionalCritical_map]
  exact dvd_trans (pow_dvd_pow _ (show 2 ≤ n - Nat.card (Set.range x) by omega)) hdv

end Matrices
