module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order
@[expose] public section
open Filter Topology Set
namespace SpectralRadii

def cut (n : ℕ) (u : ℕ → Bool) (b : Bool) : ℕ → Bool :=
  fun i => if i < n then u i else b

theorem fill (f : (ℕ → Bool) → ℝ) (hf : Continuous f) (hm : Monotone f)
    (hover : ∀ n u, f (cut (n+1) (Function.update u n true) false) ≤
      f (cut (n+1) (Function.update u n false) true)) :
    Set.range f = Set.Icc (f (fun _ => false)) (f (fun _ => true)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨hm (fun i => by simp), hm (fun i => by simp)⟩
  intro y hy
  let C := fun n => {u | f (cut n u false) ≤ y ∧ y ≤ f (cut n u true)}
  have closed (n : ℕ) : IsClosed (C n) := by
    have hc (b : Bool) : Continuous (fun u => f (cut n u b)) := by
      apply hf.comp
      apply continuous_pi
      intro i
      by_cases h : i < n
      · simpa [cut,h] using (continuous_apply i : Continuous (fun u : ℕ → Bool => u i))
      · simp [cut,h,continuous_const]
    exact (isClosed_le (hc false) continuous_const).inter
      (isClosed_le continuous_const (hc true))
  have nested (n : ℕ) : C (n+1) ⊆ C n := by
    intro u hu
    refine ⟨le_trans (hm ?_) hu.1, le_trans hu.2 (hm ?_)⟩ <;>
      intro i <;> by_cases h : i < n
    · simp [cut,h,Nat.lt_succ_of_lt h]
    · simp [cut,h]
    · simp [cut,h,Nat.lt_succ_of_lt h]
    · simp [cut,h]
  have inhabited (n : ℕ) : (C n).Nonempty := by
    induction n with
    | zero => exact ⟨fun _ => false, by simp only [C, Set.mem_ofPred_eq]; unfold cut; simpa using hy⟩
    | succ n ih =>
      obtain ⟨u,h⟩ := ih
      have edge (b : Bool) : cut (n+1) (Function.update u n b) b = cut n u b := by
        funext i
        by_cases e : i = n
        · simp [cut,e]
        · have hh : i < n+1 ↔ i < n := by omega
          simp [cut,hh,e]
      by_cases t : y ≤ f (cut (n+1) (Function.update u n false) true)
      · exact ⟨Function.update u n false, by rw [edge]; exact h.1, t⟩
      · exact ⟨Function.update u n true, (hover n u).trans (le_of_not_ge t),
          by rw [edge]; exact h.2⟩
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C nested inhabited (closed 0).isCompact closed
  have lim (b : Bool) : Tendsto (fun n => f (cut n u b)) atTop (𝓝 (f u)) := by
    apply (hf.tendsto u).comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_nhds_of_eventually_eq ((eventually_gt_atTop i).mono fun n hn => by simp [cut,hn])
  exact ⟨u,le_antisymm (le_of_tendsto (lim false) (Eventually.of_forall fun n =>
    (Set.mem_iInter.mp hu n).1)) (ge_of_tendsto (lim true) (Eventually.of_forall fun n =>
    (Set.mem_iInter.mp hu n).2))⟩
end SpectralRadii
