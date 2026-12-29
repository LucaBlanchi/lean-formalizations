module
public import Proofs.RelativeAP
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


def PrimeSet (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def modulus (A : Finset ℕ) := ∏ p ∈ A, p
def D (P : Finset ℕ) (R : ℕ) := P.powerset.filter fun A => modulus A ≤ R
def variance (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
def energy (A : Finset ℕ) := ∏ p ∈ A, variance p
def height (P : Finset ℕ) (R : ℕ) := ∑ d ∈ D P R, energy d

theorem memD : A ∈ D P R ↔ A ⊆ P ∧ modulus A ≤ R := by simp [D]
theorem PrimeSet.sub (h : PrimeSet P) (u : A ⊆ P) : PrimeSet A := fun _ e => h _ (u e)
theorem modpos (h : PrimeSet A) : 0 < modulus A := prod_pos fun p e => (h p e).pos
theorem variance_pos (h : Nat.Prime p) : 0 < variance p := by
  have v : (1:ℝ) < p := by exact_mod_cast h.one_lt
  exact inv_pos.mpr (sub_pos.mpr v)
theorem energy_pos (h : PrimeSet A) : 0 < energy A :=
  prod_pos fun p e => variance_pos (h p e)
theorem height_one (h : PrimeSet P) (r : 0 < R) : 1 ≤ height P R := by
  have he : ∅ ∈ D P R := memD.mpr ⟨empty_subset _,by simpa [modulus] using (show 1 ≤ R from r)⟩
  simpa [energy,height] using single_le_sum (f:=energy)
    (fun d hd => (energy_pos (h.sub (memD.mp hd).1)).le) he

theorem Dsize (h : PrimeSet P) (R : ℕ) : (D P R).card ≤ R := by
  have le : (D P R).card ≤ (Icc 1 R).card := by
    refine card_le_card_of_injOn modulus (fun d hd => ?_) ?_
    · exact mem_Icc.mpr ⟨modpos (h.sub (memD.mp hd).1),(memD.mp hd).2⟩
    intro a ha b hb eq
    exact (Nat.primeFactors_prod (h.sub (memD.mp ha).1)).symm.trans
      ((congrArg Nat.primeFactors eq).trans (Nat.primeFactors_prod (h.sub (memD.mp hb).1)))
  simpa using le

theorem Ddown (h : PrimeSet P) (e : A ∈ D P R) (sub : B ⊆ A) : B ∈ D P R := by
  obtain ⟨d,k⟩ := memD.mp e
  exact memD.mpr ⟨sub.trans d,(Nat.le_of_dvd (modpos (h.sub d)) (prod_dvd_prod_of_subset _ _ _ sub)).trans k⟩

def same (p : ℕ) (A B : Finset ℕ) : ℝ :=
  if p ∈ A then if p ∈ B then variance p else 0 else if p ∈ B then 0 else 1

theorem same_nn (h : Nat.Prime p) (A B) : 0 ≤ same p A B := by
  unfold same; split_ifs <;> first | exact (variance_pos h).le | norm_num

theorem diag {U : Finset ℕ} (a : A ⊆ P) (b : B ⊆ P) :
    ∏ p ∈ P \ U, same p A B = if A \ U = B \ U then energy (A \ U) else 0 := by
  split
  next e =>
    unfold energy
    have t : A \ U ⊆ P \ U := sdiff_subset_sdiff a (Subset.refl _)
    symm
    refine prod_congr rfl (g:=fun p => same p A B) ?_ |>.trans
      (prod_subset t ?_)
    · intro p hp
      have ha := (mem_sdiff.mp hp).1
      rw [e] at hp
      simp [same,ha,(mem_sdiff.mp hp).1]
    intro p hp k
    have u := (mem_sdiff.mp hp).2
    have t : p ∉ B \ U := e ▸ k
    simp [same,show p ∉ A from fun r => k (mem_sdiff.mpr ⟨r,u⟩),
      show p ∉ B from fun r => t (mem_sdiff.mpr ⟨r,u⟩)]
  next e =>
    by_contra v
    apply e
    apply Finset.ext; intro p
    have f (r : p ∈ P) (u : p ∉ U) : same p A B ≠ 0 :=
      fun z => v (prod_eq_zero (mem_sdiff.mpr ⟨r,u⟩) z)
    constructor
    · intro t; obtain ⟨r,u⟩ := mem_sdiff.mp t
      exact mem_sdiff.mpr ⟨by by_contra n; simp [same,r,n] at f; exact u (f (a r)),u⟩
    intro t; obtain ⟨r,u⟩ := mem_sdiff.mp t
    exact mem_sdiff.mpr ⟨by by_contra n; simp [same,r,n] at f; exact u (f (b r)),u⟩

end SimplexRemoval.Sieve
