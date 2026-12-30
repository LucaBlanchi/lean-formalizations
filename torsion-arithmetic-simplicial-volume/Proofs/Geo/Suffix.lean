module

public import Proofs.Geo.FrontRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Bounding torsion and the parity tail simultaneously. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

open Profile Module

def suffix (X : SSet.{u}) (m d : ℕ) :=
  ∑ e ∈ (degrees m (d%2)).filter (d ≤ ·), finrank ℚ (Cohomology ℚ X e)

variable {z : Chains ℤ X m}

lemma layer_induction (hz : RelativeCycle A z) (u : Detects A (rational z))
    (base : n + finrank ℚ (Cohomology ℚ X d) ≤ finrank ℚ (layers (rational z) {d}))
    (s : Finset ℕ) (g : d ∈ s) (h : ∀ i ∈ s, d ≤ i ∧ i ≤ m ∧ i%2 = d%2) :
    n + ∑ i ∈ s, finrank ℚ (Cohomology ℚ X i) ≤ finrank ℚ (layers (rational z) s) := by
  induction s using Finset.induction_on_max with
  | empty => simp at g
  | insert e s hs ih =>
    have he := h e (mem_insert_self _ _)
    have ht : ∀ i ∈ s, d ≤ i ∧ i ≤ m ∧ i%2 = d%2 := fun i hi => h i (mem_insert_of_mem hi)
    rcases mem_insert.mp g with rfl | g
    · have r : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
        (hs i hi).not_ge (ht i hi).1
      subst s; rw [sum_insert (notMem_empty _),sum_empty,add_zero]; exact base
    have hi : ∀ i ∈ s, i < e ∧ i % 2 = e % 2 :=
      fun i hi => ⟨hs i hi, (ht i hi).2.2.trans he.2.2.symm⟩
    rw [sum_insert (fun w => (hs e w).false),add_left_comm,cap_dimension A _ (change_cycle _ hz) u e he.2.1]
    exact (Nat.add_le_add_left (ih g ht) _).trans (layer_step A _ (change_cycle _ hz) s e he.2.1 hi)

lemma joint (hz : RelativeCycle A z) (u : Detects A z) (v : Detects A (rational z))
    (p : d+1 ≤ m) :
    Finite (Tor X (d+1)) ∧ ∃ n : ℕ,
      Nat.card (Tor X (d+1)) ≤ slots (d+1)^n ∧ suffix X m (d+1) + n ≤ z.support.card := by
  obtain ⟨T,B,e⟩ := incidence (rational z).support d
  obtain ⟨n,s,c,h,_,w⟩ := pick_minor B
  obtain ⟨f,t⟩ := torsion_card hz u p e s c h w
  refine ⟨f,n,t,?_⟩
  have b : n + finrank ℚ (Cohomology ℚ X (d+1)) ≤ finrank ℚ (layers (rational z) {d+1}) := by
    rw [add_comm,cap_dimension A _ (change_cycle _ hz) v _ p,
      ← restrict_range A _ (change_cycle _ hz) ∅ _ p (by simp)]
    exact (Nat.add_le_add_left (pivot_vectors hz p e s c h) _).trans
      (le_of_eq (LinearMap.finrank_range_add_finrank_ker _))
  rw [add_comm]
  unfold suffix
  refine (layer_induction hz v b _ ?_ ?_).trans ((Submodule.finrank_le _).trans ?_)
  · simp [degrees,p]
  · simp only [degrees,mem_filter,mem_range]
    omega
  · simp [same_support]

end Front

end CapVolume
