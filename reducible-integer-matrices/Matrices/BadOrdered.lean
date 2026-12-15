module

public import Matrices.GaloisProportion
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


namespace Matrices
open Polynomial Finset Filter Real
noncomputable section

def badOrderedFactors {r : ℕ} (k : Fin r → ℕ) (p : ℚ[X]) : Set (Fin r → ℚ[X]) :=
  {f | (∀ i, (f i).Monic ∧ (f i).natDegree = k i) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ p = ∏ i, f i ∧ ¬ RationalFullGalois k f}

/-- A monic divisor is determined by its multiset of complex roots. -/
theorem badOrderedFactors_card {r : ℕ} (k : Fin r → ℕ) {p : ℚ[X]} (hp : p.Monic) :
    (badOrderedFactors k p).Finite ∧ (badOrderedFactors k p).ncard ≤ (2^p.natDegree)^r := by
  classical
  let e := algebraMap ℚ ℂ
  let X := (p.map e).roots.powerset.toFinset
  let Y := Fintype.piFinset (fun _ : Fin r => X)
  let v := fun f : Fin r → ℚ[X] => fun i => ((f i).map e).roots
  have hm : Set.MapsTo v (badOrderedFactors k p) (Y : Set (Fin r → Multiset ℂ)) := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ?_)
    apply Polynomial.roots.le_of_dvd (hp.map e).ne_zero
    have hd : f i ∣ p := by
      rw [hf.2.2.1]
      exact dvd_prod_of_mem _ (mem_univ i)
    exact Polynomial.map_dvd e hd
  have hi : Set.InjOn v (badOrderedFactors k p) := by
    intro f hf g hg he
    funext i
    apply Polynomial.map_injective e e.injective
    have h : ((f i).map e).roots = ((g i).map e).roots := congrFun he i
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((hf.1 i).1.map e),
      (IsAlgClosed.splits _).eq_prod_roots_of_monic ((hg.1 i).1.map e),h]
  apply Set.encard_le_coe_iff_finite_ncard_le.mp
  refine (Set.encard_le_encard_of_injOn hm hi).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard,Nat.cast_le]
  have hx : X.card ≤ 2^p.natDegree := by
    refine (Multiset.toFinset_card_le (p.map e).roots.powerset).trans ?_
    rw [Multiset.card_powerset,IsAlgClosed.card_roots_map_eq_natDegree_of_injective p e.injective]
  rw [show Y.card = X.card ^ r from Fintype.card_piFinset_const _ _]
  exact Nat.pow_le_pow_left hx _

def badOrderedCount (n : ℕ) {r : ℕ} (k : Fin r → ℕ) (b : Body) (T : ℝ) :=
  ∑ A ∈ family b T (fun A : Mat n => HasBadPattern k A.charpoly),
    (badOrderedFactors k A.charpoly).ncard

theorem badOrderedCount_rate (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ T : ℝ in atTop,
      (badOrderedCount n k b T : ℝ) ≤
        C * T^(n^2-crossDegree k) * (log T)^(r-1) * exp (-a*sqrt (log T)) := by
  obtain ⟨C,a,hC,ha,h⟩ := bad_pattern_rate n hr k hk hs b
  refine ⟨(2^n)^r*C,a,by positivity,ha,?_⟩
  filter_upwards [h] with T ht
  have hu : badOrderedCount n k b T ≤ badPatternCount n k b T * (2^n)^r := by
    unfold badOrderedCount badPatternCount
    rw [← smul_eq_mul,← Finset.sum_const]
    apply sum_le_sum
    intro A _
    simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
      (badOrderedFactors_card k A.charpoly_monic).2
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at hu'
  refine hu'.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
  ring

end
end Matrices
