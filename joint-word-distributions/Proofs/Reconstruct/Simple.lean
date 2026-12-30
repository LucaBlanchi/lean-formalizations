module
public import Proofs.Reconstruct.Graph

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

def simpleWords (s : ℕ) : Subgroup (FreeGroup (Fin s)) :=
  Subgroup.closure {z | ∃ i j : Fin s, i < j ∧
    z = ⁅FreeGroup.of i, FreeGroup.of j⁆}

variable {U G H : Type} [Group U] [Group G] [Group H] {s : ℕ}

theorem extend_commute (f : FreeGroup (Fin s) →* U) (x : U)
    (h : ∀ i, Commute x (f (FreeGroup.of i))) (w : FreeGroup (Fin s)) :
    Commute x (f w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; apply Commute.one_right
  | of i => exact h i
  | inv_of i ih => rw [map_inv]; exact ih.inv_right
  | mul u v a b => rw [map_mul]; exact a.mul_right b

theorem collect (j : FreeGroup (Fin s) →* U)
    (cl : ∀ a b : U, ⁅a,b⁆ ∈ Subgroup.center U) :
    commutator (FreeGroup (Fin s)) ≤ ((simpleWords s).map j).comap j := by
  let D := (simpleWords s).map j
  have hc : D ≤ Subgroup.center U := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨i,k,_,rfl⟩
    change j ⁅FreeGroup.of i, FreeGroup.of k⁆ ∈ Subgroup.center U
    rw [map_commutatorElement]
    exact cl _ _
  let _ := Subgroup.normal_of_le_center hc
  let f := (QuotientGroup.mk' D).comp j
  have gen (i k : Fin s) (h : i < k) : Commute (f (FreeGroup.of i)) (f (FreeGroup.of k)) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff (N := D) _).mpr
    exact ⟨_,Subgroup.subset_closure ⟨i,k,h,rfl⟩,rfl⟩
  have all (i k : Fin s) : Commute (f (FreeGroup.of i)) (f (FreeGroup.of k)) := by
    rcases lt_trichotomy i k with h|rfl|h
    · exact gen i k h
    · exact Commute.refl _
    · exact (gen k i h).symm
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  have e := extend_commute f (f a) (fun i => (extend_commute f _ (all i) a).symm) b
  apply (QuotientGroup.eq_one_iff (N := D) _).mp
  change f ⁅a,b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr e

theorem joint_cl (clG : commutator G ≤ Subgroup.center G)
    (clH : commutator H ≤ Subgroup.center H)
    (a b : ((Fin s → G) → G) × ((Fin s → H) → H)) :
    ⁅a,b⁆ ∈ Subgroup.center _ := by
  apply Subgroup.mem_center_iff.mpr
  intro c
  apply Prod.ext
  · funext i
    exact Subgroup.mem_center_iff.mp (clG (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (a.1 i)) (Subgroup.mem_top (b.1 i)))) _
  · funext i
    exact Subgroup.mem_center_iff.mp (clH (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (a.2 i)) (Subgroup.mem_top (b.2 i)))) _

end WordTests.Reconstruct
