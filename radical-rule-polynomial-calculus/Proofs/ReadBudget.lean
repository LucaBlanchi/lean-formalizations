module
public import Proofs.ReadProduct
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
variable {D w : ℕ}
local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K
variable {M : Type} [DecidableEq M] [Fintype M]
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ
local notation "Y" => MvPolynomial M K
local notation "Family₁" => M → ℕ → Vec (J × T) K
variable (a : M → K) (D : ℕ) (p : M → ℕ → Vec (J × T) K)
open Function

theorem sample_budget (h : ∀ i, Good D 0 (p i)) (ht : 0 < t)
    (i : M) (hi : Good D (t-1) (p i)) (s : Finset (M × J × T))
    (hne : sample a D p s ≠ 0) :
    t-1 + (sample a D p s).totalDegree*t ≤ s.card := by
  let f (m : M) := read D (X m - C (a m)) (p m) (slice s m)
  have hn (m : M) : f m ≠ 0 := by
    intro he
    exact hne (prod_eq_zero (f := f) (mem_univ m) he)
  have e (m : M) : (if m=i then t-1 else 0)+(f m).totalDegree*t ≤ (slice s m).card := by
    have hz : (X m-C (a m) : Y).totalDegree ≤ 1 :=
      (totalDegree_sub_C_le ..).trans (totalDegree_X _).le
    split
    · subst m;exact read_degree hz hi ht _ (hn _)
    · exact read_degree hz (h m) ht _ (hn _)
  have le := sum_le_sum (s := univ) (fun m _ => e m)
  rw [sum_add_distrib,← sum_mul,slice_total] at le
  simp only [sum_ite_eq',mem_univ,ite_true] at le
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (totalDegree_finsetProd _ f)) _) le

theorem project_budget (h : ∀ i, Good D 0 (p i)) (ht : 0 < t)
    (i : M) (hi : Good D (t-1) (p i)) (P : R) (hd : P.totalDegree < D)
    (hn : project a D p P ≠ 0) :
    (project a D p P).totalDegree+1 ≤ D/t := by
  have some : ∃ e ∈ P.support, sample a D p e.support ≠ 0 := by
    by_contra! h
    apply hn
    rw [project_sum]
    exact sum_eq_zero fun e he => by rw [h e he,smul_zero]
  have lt (e : Expn) (he : e ∈ P.support) (hne : sample a D p e.support ≠ 0) :
      (sample a D p e.support).totalDegree+1 ≤ D/t := by
    have h' := sample_budget a D p h ht i hi _ hne
    have le := (exp_bound e).trans (le_totalDegree he)
    rw [Nat.le_div_iff_mul_le ht,Nat.succ_mul]
    omega
  obtain ⟨e,he,hne⟩ := some
  have ge := lt e he hne
  suffices hh : (project a D p P).totalDegree ≤ D/t-1 by omega
  rw [project_sum]
  apply totalDegree_finsetSum_le
  intro u hu
  by_cases hn : sample a D p u.support = 0
  · simp [hn]
  exact (totalDegree_smul_le ..).trans (by have := lt u hu hn;omega)

end RadicalPC.Substitution
