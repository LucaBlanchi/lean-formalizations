module
public import Proofs.Radical
public import Proofs.Diagonal
public import Mathlib.NumberTheory.PrimeCounting
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


theorem split_height (h : PrimeSet P) {S : Finset ℕ} (u : PrimeSet S) (R : ℕ) :
    height P R ≤ height (P \ S) R * ∏ p ∈ S, (1+variance p) := by
  let f (A : Finset ℕ) := (A \ S, A ∩ S)
  have he : Set.InjOn f ↑(D P R) := by
    intro A _ B _ u
    obtain ⟨e,g⟩ := Prod.mk.inj u
    exact (sdiff_union_inter A S).symm.trans ((congrArg₂ (· ∪ ·) e g).trans (sdiff_union_inter B S))
  rw [prod_one_add,height,height,sum_mul_sum]
  let g (z : Two) := energy z.1 * energy z.2
  change _ ≤ ∑ a ∈ D (P \ S) R, ∑ b ∈ S.powerset, g (a,b)
  rw [← sum_product]
  apply sum_le_sum_of_injOn f he
  · intro y hy
    obtain ⟨A,u,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨memD.mpr ⟨sdiff_subset_sdiff (memD.mp u).1 (Subset.refl _),
      (memD.mp (Ddown h (B:=A \ S) u sdiff_subset)).2⟩,mem_powerset.mpr inter_subset_right⟩
  · intro A _
    show energy A ≤ energy (A \ S) * energy (A ∩ S)
    have d : Disjoint (A \ S) (A ∩ S) := disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_inter.mp r).2
    rw [energy,energy,energy,← prod_union d,sdiff_union_inter]
  · intro z hz _
    obtain ⟨a,b⟩ := mem_product.mp hz
    have q := u.sub (mem_powerset.mp b)
    exact mul_nonneg (energy_pos (h.sub ((memD.mp a).1.trans sdiff_subset))).le (energy_pos q).le


def primorial (w : ℕ) := modulus (Nat.primesLE w)
def large (w R : ℕ) := Nat.primesLE R \ Nat.primesLE w
theorem smallPrime (w) : PrimeSet (Nat.primesLE w) := fun _ h => (Nat.mem_primesLE.mp h).2
theorem largePrime (w R) : PrimeSet (large w R) := (smallPrime R).sub sdiff_subset
theorem large_lt (h : p ∈ large w R) : w < p := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact lt_of_not_ge fun r => b (Nat.mem_primesLE.mpr ⟨r,(Nat.mem_primesLE.mp a).2⟩)
theorem large_le (h : p ∈ large w R) : p ≤ R := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1
theorem primorial_pos (w) : 0 < primorial w := modpos (smallPrime w)
theorem primes_primorial (w) : (primorial w).primeFactors = Nat.primesLE w :=
  Nat.primeFactors_prod (smallPrime w)

def ratio (w : ℕ) : ℝ := ((primorial w).totient:ℝ) / primorial w
theorem ratio_pos (w : ℕ) : 0 < ratio w :=
  div_pos (by exact_mod_cast Nat.totient_pos.mpr (primorial_pos w)) (by exact_mod_cast primorial_pos w)

theorem euler (w : ℕ) : ratio w * ∏ p ∈ Nat.primesLE w, (1+variance p) = 1 := by
  have t := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors (primorial w))
  rw [primes_primorial] at t
  push_cast at t
  have n : (primorial w:ℝ) ≠ 0 := by exact_mod_cast (primorial_pos w).ne'
  rw [ratio,t,mul_div_cancel_left₀ _ n,← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (smallPrime w p hp).one_lt
  have e : (p:ℝ)-1 ≠ 0 := by linarith
  have v : (p:ℝ) ≠ 0 := by linarith
  unfold variance
  field_simp
  ring

theorem height_lower (w R : ℕ) : ratio w * Real.log R ≤ height (large w R) R := by
  have l := (log_le_height (R:=R) _ (smallPrime R) (fun _ p r => Nat.mem_primesLE.mpr ⟨r,p⟩)).trans
    (split_height (smallPrime R) (smallPrime w) R)
  have v := mul_le_mul_of_nonneg_left l (ratio_pos w).le
  rwa [mul_left_comm (ratio w) (height _ _),euler,mul_one] at v

end SimplexRemoval.Sieve
