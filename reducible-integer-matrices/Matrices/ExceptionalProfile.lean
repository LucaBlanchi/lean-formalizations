module

public import Matrices.ExceptionalCounts
public import Matrices.ExceptionalRootAction
public import Matrices.ExceptionalRootAction
public import Matrices.ExceptionalRootReduction
public import Matrices.ExceptionalCritical
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Matrices.ExceptionalQ
public import Matrices.ExceptionalDiscriminant

@[expose] public section

namespace Matrices

open NumberField Module Polynomial
attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_proper {n : ℕ} (f : ℚ[X]) [h : Fact (Irreducible f)]
    (hd : f.natDegree = n) (P : ℤ[X]) (he : P.map (algebraMap ℤ ℚ) = f)
    (hbad : ¬FullSymmetric n f) :
    (exceptionalAction (AdjoinRoot f) f.SplittingField).range ≠ ⊤ := by
  classical
  intro hf
  let e : Fin n ≃ (AdjoinRoot f →ₐ[ℚ] f.SplittingField) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, exceptional_embedding_card,
      exceptional_root_degree, hd])
  let a (_ : Fin 1) (j : Fin n) := e j (AdjoinRoot.root f)
  have hr : DistinctRoots (k := fun _ : Fin 1 => n) (fun _ => P) a := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ heq
      have hh : x = y := e.injective (AdjoinRoot.algHom_ext heq)
      cases Subsingleton.elim i j
      cases hh
      rfl
    · intro i j
      rw [aeval_eq_aeval_map (φ := algebraMap ℤ ℚ) (by exact Subsingleton.elim _ _), he]
      exact AdjoinRoot.aeval_algHom_eq_zero f (e j)
  have ha : rootAction (k := fun _ : Fin 1 => n) a = ⊤ := by
    apply top_unique
    intro σ _
    let τ := (e.symm.trans (σ 0)).trans e
    obtain ⟨g,hg⟩ := (show τ ∈ (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      by rw [hf]; trivial)
    refine ⟨g, fun i j => ?_⟩
    have hh := DFunLike.congr_fun (Equiv.ext_iff.mp hg (e j)) (AdjoinRoot.root f)
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply] at hh
    rw [Subsingleton.elim i 0]
    exact hh
  apply hbad
  refine ⟨fun _ => P,fun _ => he,?_⟩
  have hh (F : ℚ[X]) [NumberField F.SplittingField] (heq : F = f) :
      ∃ b : Fin 1 → Fin n → F.SplittingField,
        DistinctRoots (k := fun _ : Fin 1 => n) (fun _ => P) b ∧
        rootAction (k := fun _ : Fin 1 => n) b = ⊤ := by
    subst F
    exact ⟨a,hr,ha⟩
  exact hh ((∏ _i : Fin 1, P).map (algebraMap ℤ ℚ)) (by simpa using he)

end Matrices

namespace Matrices

open NumberField Module Polynomial Finset

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

/-- An integral power basis has discriminant equal to the field
discriminant times an integral square, with no maximality hypothesis. -/
theorem exceptional_index {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (h : IsIntegral ℤ pb.gen) :
    ∃ z : ℤ, Algebra.discr ℚ pb.basis = (z:ℚ)^2 * (discr K:ℚ) := by
  classical
  let e := (integralBasis K).indexEquiv pb.basis
  let b := (integralBasis K).reindex e
  have hint : IsIntegral ℤ (b.toMatrix pb.basis).det := by
    apply IsIntegral.det
    intro i j
    rw [Basis.toMatrix_apply, pb.basis_eq_pow]
    let a : 𝓞 K := ⟨_,h.pow j.val⟩
    change IsIntegral ℤ (b.repr (algebraMap (𝓞 K) K a) i)
    simp only [b,Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨z,?_⟩
  rw [← b.toMatrix_map_vecMul pb.basis, Algebra.discr_of_matrix_vecMul, ← hz, coe_discr]
  unfold b
  rw [Basis.coe_reindex, Algebra.discr_reindex]
  rfl

theorem exceptional_resultant_norm (f : ℚ[X]) [h : Fact (Irreducible f)]
    (hm : f.Monic) (G : ℚ[X]) (k : ℕ) (hg : G.natDegree ≤ k) :
    resultant f G f.natDegree k = Algebra.norm ℚ (aeval (AdjoinRoot.root f) G) := by
  classical
  let J := AdjoinRoot f →ₐ[ℚ] ℂ
  let x (σ : J) := σ (AdjoinRoot.root f)
  let ψ := algebraMap ℚ ℂ
  have hc : Fintype.card J = f.natDegree := by
    rw [AlgHom.card, exceptional_root_degree]
  have hi : Function.Injective x := fun _ _ he => AdjoinRoot.algHom_ext he
  have hh := exceptional_distinct_product x hi _ (hm.map ψ)
    ((hm.natDegree_map ψ).trans hc.symm) fun i => by
      rw [IsRoot, eval_map_algebraMap]
      exact AdjoinRoot.aeval_algHom_eq_zero f i
  let s := univ.val.map x
  have he : f.map ψ = (s.map (fun x => X-C x)).prod := by
    rw [Multiset.map_map]; exact hh
  have hs : s.card = f.natDegree := by simp [s,hc]
  apply ψ.injective
  rw [← resultant_map_map, he, ← hs,
    exceptional_multiset_resultant s _ k (natDegree_map_le.trans hg),
    Algebra.norm_eq_prod_embeddings]
  simp only [s,Multiset.map_map,Function.comp_def,ψ,eval_map_algebraMap,x,
    aeval_algHom_apply,Finset.prod]
  rfl

end Matrices

namespace Matrices

open NumberField Module Polynomial

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_square_class {n : ℕ} (_hn : 0 < n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (a : ℤ)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : (g+C a).map (algebraMap ℤ ℚ) = f) :
    ∃ z : ℤ, (exceptionalCritical n g).eval a =
      (-1)^(n*(n-1)/2) * discr (AdjoinRoot f) * z^2 := by
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd]; omega
  have hm' : (g + C a).Monic := hm.add_of_left (degree_lt_degree hc)
  have hd' : (g + C a).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt hc).trans hd
  have hf : f.natDegree = n := by rw [← he, hm'.natDegree_map, hd']
  have hf' : f.Monic := he ▸ hm'.map _
  have hx : IsIntegral ℤ (AdjoinRoot.powerBasis h.out.ne_zero).gen := by
    refine ⟨g+C a,hm',?_⟩
    change aeval (AdjoinRoot.root f) (g+C a) = 0
    rw [AdjoinRoot.aeval_eq_of_algebra, he, AdjoinRoot.mk_self]
  obtain ⟨z,hz⟩ := exceptional_index _ hx
  refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
  have hnorm := exceptional_resultant_norm f hf' (derivative f) (n-1)
    ((natDegree_derivative_le f).trans_eq (by rw [hf]))
  erw [Algebra.discr_powerBasis_eq_norm ℚ (AdjoinRoot.powerBasis h.out.ne_zero), AdjoinRoot.minpoly_powerBasis_gen_of_monic hf',
    AdjoinRoot.powerBasis_gen, ← hnorm, exceptional_root_degree f, hf] at hz
  have hev : ((eval a (exceptionalCritical n g):ℤ):ℚ) = resultant f (derivative f) n (n-1) := by
    rw [exceptionalCritical_eval, resultant_comm, mul_comm (n-1) n, (Nat.even_mul_pred_self n).neg_one_pow,
      one_mul]
    change algebraMap ℤ ℚ _ = _
    rw [← resultant_map_map, he]
    have hder : derivative f = (derivative g).map (algebraMap ℤ ℚ) := by
      rw [← he,derivative_map,derivative_add, derivative_C, add_zero]
    rw [hder]
  rw [hev]
  push_cast
  let c := (-1:ℚ)^(n*(n-1)/2)
  have hs : c^2 = 1 := by unfold c; rw [pow_right_comm, neg_sq, one_pow, one_pow]
  calc
    _ = c * (c * resultant f (derivative f) n (n-1)) := by rw [← mul_assoc, ← sq, hs, one_mul]
    _ = _ := by rw [show c * resultant f (derivative f) n (n-1) = _ from hz]; unfold c; ring

end Matrices

namespace Matrices

open NumberField Module Finset

def exceptionalWildBound (n : ℕ) :=
  ∏ p ∈ Icc 1 n, p ^ (n * (1+n.factorial.factorization p))

def exceptionalPrimes (n D : ℕ) :=
  D.primeFactors.filter (fun p => n < p)

theorem mem_exceptionalPrimes {p n D : ℕ} (hD : D ≠ 0) :
    p ∈ exceptionalPrimes n D ↔ p.Prime ∧ p ∣ D ∧ n < p := by
  simp [exceptionalPrimes, Nat.mem_primeFactors, hD, and_assoc]

theorem exceptional_wild {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hd : finrank ℚ K = n) :
    ∃ b ∈ Icc 1 (exceptionalWildBound n), (discr K).natAbs =
      b * ∏ p ∈ exceptionalPrimes n (discr K).natAbs, p ^ (discr K).natAbs.factorization p := by
  let D := (discr K).natAbs
  have hn : D ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  let s := D.primeFactors.filter (fun p => ¬n < p)
  have hs : s ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp h).1.pos,le_of_not_gt h'⟩
  refine ⟨∏ p ∈ s, p^D.factorization p, mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · exact one_le_prod₀ fun p hp => one_le_pow₀ (mem_Icc.mp (hs hp)).1
  · unfold exceptionalWildBound
    refine le_trans (b := ∏ p ∈ s, p^(n*(1+n.factorial.factorization p))) ?_
      (prod_le_prod_of_subset_of_one_le₀ hs (fun _ _ => Nat.zero_le _)
        fun p hp _ => one_le_pow₀ (mem_Icc.mp hp).1)
    refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
      Nat.pow_le_pow_right (mem_Icc.mp (hs hp)).1 ?_
    have hw := exceptional_discr_wild (K := K) (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
    rwa [hd] at hw
  · rw [mul_comm]
    exact (Nat.prod_primeFactors_pow_factorization hn).trans
      (prod_filter_mul_prod_filter_not (s := D.primeFactors) (fun p => n < p)
        (fun p => p^D.factorization p)).symm

theorem exceptional_prime_product_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {z : ℤ} (hz : ∀ p ∈ S, (p:ℤ) ∣ z) : ((∏ p ∈ S,p : ℕ):ℤ) ∣ z := by
  by_cases he : z = 0
  · simp [he]
  have sub : S ⊆ z.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hs p hp, Int.natCast_dvd.mp (hz p hp),
      Int.natAbs_ne_zero.mpr he⟩
  exact Int.natCast_dvd.mpr ((prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans
    (Nat.prod_primeFactors_dvd z.natAbs))

end Matrices

namespace Matrices

open NumberField Module Polynomial MulAction Finset

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

def exceptionalRadical (n D : ℕ) := ∏ p ∈ exceptionalPrimes n D, p

/-- The arithmetic data needed to sieve a constant term. Taking d equal
to the signed field discriminant avoids selecting squarefree representatives. -/
structure ExceptionalProfile (n : ℕ) (g : ℤ[X]) (a : ℤ) (D : ℕ) : Prop where
  positive : 0 < D
  tame : ∀ p ∈ exceptionalPrimes n D, D.factorization p ∈ Icc 2 (n-1)
  wild : ∃ b ∈ Icc 1 (exceptionalWildBound n), D =
    b * ∏ p ∈ exceptionalPrimes n D, p ^ D.factorization p
  root : (exceptionalRadical n D:ℤ) ∣ (exceptionalCritical n g).eval a
  obstruction : (exceptionalRadical n D:ℤ) ∣ sieveResultant (exceptionalCritical n g)
  square : ∃ d : ℤ, d.natAbs = D ∧ ∃ z : ℤ, d * (exceptionalCritical n g).eval a = z^2

theorem exceptional_profile {n : ℕ} (hn : 2 ≤ n) (g : ℤ[X]) (hm : g.Monic)
    (hd : g.natDegree = n) (a : ℤ)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : (g+C a).map (algebraMap ℤ ℚ) = f)
    (hprim : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    (hbad : ¬FullSymmetric n f) :
    ExceptionalProfile n g a (discr (AdjoinRoot f)).natAbs := by
  have hc : (C a).natDegree < g.natDegree := by rw [natDegree_C, hd]; omega
  have hm' : (g + C a).Monic := hm.add_of_left (degree_lt_degree hc)
  have hd' : (g + C a).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt hc).trans hd
  have hf : f.natDegree = n := by rw [← he, hm'.natDegree_map, hd']
  have hproper := exceptional_proper f hf _ he hbad
  let D := (discr (AdjoinRoot f)).natAbs
  have hnz : D ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero _)
  have hp (p : ℕ) (h : p ∈ exceptionalPrimes n D) :=
    (mem_exceptionalPrimes hnz).mp h
  have hq (p : ℕ) (h : p ∈ exceptionalPrimes n D) :=
    exceptional_prime_dvd_Q hn (hp p h).1 (hp p h).2.2 g hm hd a f he hprim hproper (hp p h).2.1
  refine ⟨Nat.pos_of_ne_zero hnz,?_,exceptional_wild ((exceptional_root_degree f).trans hf),
    exceptional_prime_product_dvd (fun p h => (hp p h).1) (fun p h => (hq p h).1),
    exceptional_prime_product_dvd (fun p h => (hp p h).1) (fun p h => (hq p h).2),?_⟩
  · intro p h
    obtain ⟨hl,hu⟩ := exceptional_root_tame f hprim hproper (hp p h).1
      (hf.trans_lt (hp p h).2.2) (hp p h).2.1
    exact mem_Icc.mpr ⟨hl,by omega⟩
  · obtain ⟨z,hz⟩ := exceptional_square_class (by omega) g hm hd a f he
    let d := (-1:ℤ)^(n*(n-1)/2) * discr (AdjoinRoot f)
    refine ⟨d,by simp [d, Int.natAbs_mul, Int.natAbs_pow],d*z,?_⟩
    rw [hz]
    unfold d
    ring

end Matrices
