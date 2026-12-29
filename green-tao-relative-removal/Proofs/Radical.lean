module
public import Proofs.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


def fibre (R : ℕ) (A : Finset ℕ) := (Icc 1 R).filter (fun n => n.primeFactors = A)
def mass (R : ℕ) (A : Finset ℕ) := ∑ n ∈ fibre R A, (n:ℝ)⁻¹

theorem peel (R : ℕ) (hp : p.Prime) (e : p ∉ A) :
    (p:ℝ) * mass R (insert p A) ≤ mass R (insert p A) + mass R A := by
  let S := fibre R (insert p A)
  have f (n) (hn : n ∈ S) : n / p * p = n := by
    have d := (mem_filter.mp hn).2
    exact Nat.div_mul_cancel (Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by simp [d])).2.1
  have v (n) (hn : n ∈ S) : n / p ∈ S ∪ fibre R A := by
    obtain ⟨t,s⟩ := mem_filter.mp hn
    obtain ⟨q,u⟩ := mem_Icc.mp t
    have pos : n / p ≠ 0 := by intro z; have g := f _ hn; rw [z,zero_mul] at g; omega
    have r := mem_Icc.mpr (show 1 ≤ n / p ∧ n / p ≤ R from
      ⟨Nat.one_le_iff_ne_zero.mpr pos,(Nat.div_le_self _ _).trans u⟩)
    have l := Nat.primeFactors_mul pos hp.ne_zero
    rw [f _ hn,s,hp.primeFactors] at l
    by_cases h : p ∈ (n/p).primeFactors
    · exact mem_union_left _ (mem_filter.mpr ⟨r,by
        rw [l,union_eq_left.mpr (singleton_subset_iff.mpr h)]⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨r,?_⟩)
    have k := congrArg (fun x : Finset ℕ => x.erase p) l
    simpa [e,h,Finset.erase_union_distrib] using k.symm
  have dis : Disjoint S (fibre R A) := by
    refine disjoint_left.mpr fun n a b => e ?_
    have t := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
    exact t ▸ mem_insert_self _ _
  unfold mass
  rw [← sum_union dis,mul_sum]
  apply sum_le_sum_of_injOn (fun n => n/p)
  · intro a ha b hb k
    exact (f _ ha).symm.trans ((congrArg (· * p) k).trans (f _ hb))
  · intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact v n hn
  · intro n hn
    have t : (n:ℝ) = ((n/p:ℕ):ℝ)*p := by exact_mod_cast (f n hn).symm
    rw [t,mul_inv,← mul_assoc,mul_comm (p:ℝ),mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero),
      mul_one]
  · intros; positivity

theorem mass_le (R) (h : PrimeSet A) : mass R A ≤ energy A := by
  induction A using Finset.induction_on with
  | empty =>
    have t : fibre R ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨d,r⟩ := mem_filter.mp hn
      have u := (mem_Icc.mp d).1
      by_contra v
      have f := Nat.minFac_prime (show n ≠ 1 by simpa using v)
      have a := Nat.mem_primeFactors.mpr ⟨f,Nat.minFac_dvd n,show n ≠ 0 by omega⟩
      simp [r] at a
    exact (sum_le_sum_of_subset_of_nonneg t (f:=fun n : ℕ => (n:ℝ)⁻¹) (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (by simp [energy])
  | @insert p A e ih =>
    have hp := h _ (mem_insert_self _ _)
    have pos : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    rw [energy,prod_insert e,variance,le_inv_mul_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    have t := peel R hp e
    have b := ih (h.sub (subset_insert _ _))
    unfold energy at b
    linarith

theorem log_le_height (P : Finset ℕ) (h : PrimeSet P)
    (u : ∀ p : ℕ, p.Prime → p ≤ R → p ∈ P) :
    Real.log R ≤ height P R := by
  have v := log_le_harmonic_floor R (by positivity)
  rw [Nat.floor_natCast,harmonic_eq_sum_Icc] at v
  push_cast at v
  have t (n) (hn : n ∈ Icc 1 R) : n.primeFactors ∈ D P R := by
    have d := mem_Icc.mp hn
    refine memD.mpr ⟨?_,(Nat.le_of_dvd d.1 (Nat.prod_primeFactors_dvd n)).trans d.2⟩
    intro p hp
    obtain ⟨e,g,_⟩ := Nat.mem_primeFactors.mp hp
    exact u p e ((Nat.le_of_dvd d.1 g).trans d.2)
  rw [← sum_fiberwise_of_maps_to t] at v
  exact v.trans (sum_le_sum fun A a => mass_le R (h.sub (memD.mp a).1))

end SimplexRemoval.Sieve
