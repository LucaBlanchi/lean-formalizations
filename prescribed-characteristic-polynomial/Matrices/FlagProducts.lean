module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section


open Polynomial Finset
namespace Matrices

variable {K : Type*} [Field K] {r : ℕ}

noncomputable def prefixProduct (f : Fin r → K[X]) (i : ℕ) : K[X] :=
  ∏ j : Fin r with j.val < i, f j

noncomputable def suffixProduct (f : Fin r → K[X]) (i : ℕ) : K[X] :=
  ∏ j : Fin r with i ≤ j.val, f j

theorem prefix_mul_suffix (f : Fin r → K[X]) (i : ℕ) :
    prefixProduct f i * suffixProduct f i = ∏ j, f j := by
  simpa only [prefixProduct, suffixProduct, not_lt] using
    prod_filter_mul_prod_filter_not univ (fun j : Fin r => j.val < i) f

theorem prefix_coprime_suffix {f : Fin r → K[X]}
    (hf : Pairwise fun j k => IsCoprime (f j) (f k)) (i : ℕ) :
    IsCoprime (prefixProduct f i) (suffixProduct f i) := by
  refine IsCoprime.prod_left fun j hj => IsCoprime.prod_right fun k hk => hf ?_
  have h : j.val < k.val := lt_of_lt_of_le (mem_filter.mp hj).2 (mem_filter.mp hk).2
  exact ne_of_lt (Fin.lt_def.mpr h)

variable {f : Fin r → K[X]}

theorem prefixProduct_monic (hf : ∀ j, (f j).Monic) (i : ℕ) :
    (prefixProduct f i).Monic :=
  monic_prod_of_monic _ f (fun j _ => hf j)

theorem suffixProduct_monic (hf : ∀ j, (f j).Monic) (i : ℕ) :
    (suffixProduct f i).Monic :=
  monic_prod_of_monic _ f (fun j _ => hf j)

theorem prefixProduct_natDegree (hf : ∀ j, (f j).Monic) (i : ℕ) :
    (prefixProduct f i).natDegree = ∑ j : Fin r with j.val < i, (f j).natDegree := by
  unfold prefixProduct
  apply natDegree_prod_of_monic
  exact fun j _ => hf j

theorem suffixProduct_natDegree (hf : ∀ j, (f j).Monic) (i : ℕ) :
    (suffixProduct f i).natDegree = ∑ j : Fin r with i ≤ j.val, (f j).natDegree := by
  unfold suffixProduct
  apply natDegree_prod_of_monic
  exact fun j _ => hf j

theorem prefixProduct_dvd (f : Fin r → K[X]) {i j : ℕ} (h : i ≤ j) :
    prefixProduct f i ∣ prefixProduct f j := by
  apply prod_dvd_prod_of_subset
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hk).2 h⟩

theorem suffixProduct_dvd (f : Fin r → K[X]) {i j : ℕ} (h : i ≤ j) :
    suffixProduct f j ∣ suffixProduct f i := by
  apply prod_dvd_prod_of_subset
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hk).2⟩

end Matrices
