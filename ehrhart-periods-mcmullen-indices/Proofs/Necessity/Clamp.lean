module
public import Proofs.Necessity.Union

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}

variable {D h j k : ℕ}

theorem clamp (hg : Good V s) (hV : ∀ i, Grid ((E i:ℝ) • V i))
    {T : Finset J} (sub : T ⊆ s) (dis : Disjoint T A) (eq : ∀ i ∈ T, E i = D) :
    diff D T.card (size V m s E A) = size V m s E (T ∪ A) := by
  induction T using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i t hi ih =>
    rw [disjoint_insert_left] at dis
    rw [insert_subset_iff] at sub
    rw [card_insert_of_notMem hi, succ, ← eq i (mem_insert_self _ _),
      recur hg sub.1 dis.1 (hV i), eq i (mem_insert_self _ _),
      ih sub.2 (disjoint_insert_right.mpr ⟨hi,dis.2⟩) (fun j hj => eq j (mem_insert_of_mem hj))]
    ext; simp

omit [Fintype ι] [LinearOrder J] in
theorem bound (hw : w ∈ W V m s E s n) : n ≤ (∑ i,E i:ℕ) := by
  suffices (n:ℝ) ≤ ∑ i,(E i:ℝ) by exact_mod_cast this
  rw [← hw.2.1]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · exact (hw.2.2.2 i hi).1
  exact le_trans (le_of_not_gt fun h => hi ((hw.1.2 i).2 (.inr h))) (Nat.cast_nonneg _)

omit [Fintype ι] [LinearOrder J] in
theorem done : Ends (size V m s E s) := by
  filter_upwards [eventually_gt_atTop ((∑ i,E i : ℕ) : ℤ)] with n hn
  have he : W V m s E s n = ∅ := Set.eq_empty_of_forall_notMem fun _ hw => hn.not_ge (bound hw)
  simp [size,he]

theorem clamps_end (hg : Good V s) (hV : ∀ i, Grid ((E i:ℝ) • V i))
    {T U : Finset J} (eq : T ∪ U = s) (dis : Disjoint T U)
    (ht : ∀ i ∈ T, E i = D) (hu : ∀ i ∈ U, E i = h)
    (lt : T.card ≤ j) (lu : U.card ≤ k) :
    Ends (diff D j (diff h k (size V m s E ∅))) := by
  apply Ends.next (i:=T.card) _ lt
  rw [commute]
  apply Ends.next (i:=U.card) _ lu
  rw [commute,clamp hg hV (eq ▸ subset_union_right) (by simp) hu, union_empty,
    clamp hg hV (eq ▸ subset_union_left) dis ht, eq]
  exact done

end EhrhartCaps.Nec
