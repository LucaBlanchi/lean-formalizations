module
public import Proofs.Divisors
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


abbrev Two := Finset ℕ × Finset ℕ
abbrev pairs (P : Finset ℕ) (R : ℕ) := D P R ×ˢ D P R
def ref (U P : Finset ℕ) (z : Two) := ∏ p ∈ P \ U, same p z.1 z.2

theorem ref_nonneg (h : PrimeSet P) (U) (z : Two) : 0 ≤ ref U P z :=
  prod_nonneg fun _ hp => same_nn (h _ (mem_sdiff.mp hp).1) _ _

theorem reference (P : Finset ℕ) (R : ℕ) :
    ∑ d ∈ pairs P R, ref ∅ P d = height P R := by
  rw [pairs,sum_product]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem a ha]
  · simpa [ref] using (diag (U:=∅) (memD.mp ha).1 (memD.mp ha).1)
  intro b hb e
  simpa [ref,Ne.symm e] using (diag (U:=∅) (memD.mp ha).1 (memD.mp hb).1)

theorem reference_off (h : PrimeSet P) (R) (U : Finset ℕ) :
    ∑ d ∈ pairs P R, ref U P d ≤ height P R * 4^U.card := by
  let L := (pairs P R).filter (fun z => z.1 \ U = z.2 \ U)
  have cut : ∑ d ∈ pairs P R, ref U P d = ∑ d ∈ L, ref U P d := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro d hd v
    obtain ⟨a,b⟩ := mem_product.mp hd
    rw [ref,diag (memD.mp a).1 (memD.mp b).1,ite_eq_right (fun r => v (mem_filter.mpr ⟨hd,r⟩))]
  let E (z : Two) := (z.1 \ U, z.1 ∩ U,z.2 ∩ U)
  have inj : Set.InjOn E ↑L := by
    intro z hz y hy e
    have d := (mem_filter.mp hz).2
    have r := (mem_filter.mp hy).2
    obtain ⟨a,b,c⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact Prod.ext (by rw [← sdiff_union_inter z.1 U,a,b,sdiff_union_inter])
      (by rw [← sdiff_union_inter z.2 U,← d,a,r,c,sdiff_union_inter])
  rw [cut]
  let S := D P R ×ˢ (U.powerset ×ˢ U.powerset)
  have eq : ∑ y ∈ S, energy y.1 = height P R * 4^U.card := by
    rw [sum_product]
    simp only [sum_const,card_product,card_powerset,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,← mul_sum,← mul_pow]
    norm_num [height,mul_comm]
  rw [← eq]
  apply sum_le_sum_of_injOn E inj
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨Ddown h (mem_product.mp (mem_filter.mp hz).1).1 sdiff_subset,
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩⟩
  · intro z hz
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
    rw [ref,diag (memD.mp a).1 (memD.mp b).1,ite_eq_left (mem_filter.mp hz).2]
  · intro y hy _
    exact (energy_pos (h.sub (memD.mp (mem_product.mp hy).1).1)).le

variable [DecidableEq T]
def tuples (T : Type) [Fintype T] [DecidableEq T] (P : Finset ℕ) (R : ℕ) :=
  Fintype.piFinset (fun _ : T => pairs P R)
def base (p : ℕ) (z : T → Two) := ∏ i, same p (z i).1 (z i).2

theorem tensor (P U : Finset ℕ) (R) :
    ∑ z ∈ tuples T P R, ∏ p ∈ P \ U, base p z =
      (∑ d ∈ pairs P R, ref U P d)^Fintype.card T := by
  have t := prod_univ_sum (fun _ : T => pairs P R) (fun _ d => ref U P d)
  rw [prod_const,card_univ] at t
  rw [t]
  exact sum_congr rfl (fun z _ => prod_comm)

end SimplexRemoval.Sieve
