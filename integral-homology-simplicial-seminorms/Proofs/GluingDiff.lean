module

public import Proofs.Gluing

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam.Bond

open Finset
open scoped Classical BigOperators
noncomputable section

variable {E G : Type} [Group E] [Group G] {e : E →* G} {A : Subgroup E} {n : ℕ}
    (B : Bond e A) {f g : C E n}

theorem finite_terms (hn : 3 ≤ n) (ha : alt f) (hi : invariant f) (hv : vanishes A f)
    (t : Fin n → G) : Function.HasFiniteSupport
      (fun p : Centers B.parts => B.term f (frame p t)) := by
  obtain ⟨s,_,h⟩ := centers_cover B.free hn t
  exact s.finite_toSet.subset (fun p hp => h p (B.term_visible ha hi hv hp))

theorem glue_linear (hn : 3 ≤ n) (ha : alt f) (hi : invariant f) (hv : vanishes A f)
    (ha' : alt g) (hi' : invariant g) (hv' : vanishes A g) (r : ℝ) :
    B.glue (r • f + g) = r • B.glue f + B.glue g := by
  funext t
  have h : Function.HasFiniteSupport (fun p : Centers B.parts => r * B.term f (frame p t)) :=
    (B.finite_terms hn ha hi hv t).subset fun _ h => right_ne_zero_of_mul h
  simp only [glue,term,average_linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_finsum]
  exact finsum_add_distrib h (B.finite_terms hn ha' hi' hv' t)

theorem term_d (f : C E n) : d (B.term f) = B.term (d f) := by
  funext t
  exact (average_d (w := B.pick ∘ t) (fun _ => B.pick_ne _) f).symm

theorem glue_d (hn : 3 ≤ n) (ha : alt f) (hi : invariant f) (hv : vanishes A f) :
    d (B.glue f) = B.glue (d f) := by
  funext t
  let L := fun i (p : Centers B.parts) => B.term f (frame p (face t i))
  have hs : (⋃ i, Function.support (L i)).Finite :=
    Set.finite_iUnion (fun i => B.finite_terms hn ha hi hv (face t i))
  let s := hs.toFinset
  have hf (i) : B.glue f (face t i) = ∑ p ∈ s, L i p :=
    finsum_eq_sum_of_support_subset _ (fun p h => hs.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,h⟩))
  have hg (p : Centers B.parts) : B.term (d f) (frame p t) = ∑ i, sign i * L i p := by
    rw [← B.term_d]
    rfl
  have h : B.glue (d f) t = ∑ p ∈ s, B.term (d f) (frame p t) := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    apply hs.mem_toFinset.mpr
    by_contra he
    apply hp
    change B.term (d f) (frame p t) = 0
    rw [hg]
    apply sum_eq_zero
    intro i _
    have hz : L i p = 0 := by_contra (fun he' => he (Set.mem_iUnion.mpr ⟨i,he'⟩))
    rw [hz,mul_zero]
  rw [h]
  unfold d
  simp only [hf,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => (hg p).symm

theorem glue_closed (hn : 3 ≤ n) (ha : alt f) (hi : invariant f) (hv : vanishes A f)
    (hc : d f = 0) : d (B.glue f) = 0 := by
  rw [B.glue_d hn ha hi hv,hc]
  funext t
  exact finsum_eq_zero_of_forall_eq_zero (fun p => Finset.expect_eq_zero (fun _ _ => rfl))

end
end ZeroSeminorm.Diagonal.Amalgam.Bond
