module

public import Proofs.Tree

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Group E] {n : ℕ} {f : C E n}

def orientation (i : Bool) : ℝ := if i then -1 else 1

def treeSum (f : C E n) : C (Double E) n :=
  fun t => ∑ᶠ v, orientation v.1 * f (view v ∘ t)

section
variable {ι : Type}

theorem vertex_view (i : ι) (x : Multiple ι E) :
    ∃ a : E, ∀ z, view (vertex i x) z = a * proj i (x⁻¹*z) := by
  let v := vertex i x
  have he : (↑(repr v) : Multiple ι E ⧸ (inc i).range) = ↑x := QuotientGroup.out_eq' v.2
  obtain ⟨a,ha⟩ := QuotientGroup.eq.mp he
  refine ⟨a,fun z => ?_⟩
  rw [← inc_proj,ha,mul_assoc,mul_inv_cancel_left]
  rfl

theorem finite_views (hn : 3 ≤ n) (t : Fin n → Multiple ι E) :
    {v : Vertex ι E | Function.Injective (view v ∘ t)}.Finite :=
  Set.Subsingleton.finite (fun _ hu _ hv => unique_view hn hu hv)

end

theorem tree_formula (_hn : 3 ≤ n) (ha : alt f) (t : Fin n → Double E)
    {s : Finset (Vertex Bool E)}
    (hs : ∀ v, Function.Injective (view v ∘ t) → v ∈ s) :
    treeSum f t = ∑ v ∈ s, orientation v.1 * f (view v ∘ t) := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  exact hs v (ha.no_repeat _ (right_ne_zero_of_mul hv))

theorem tree_value (hn : 3 ≤ n) (ha : alt f) (t : Fin n → Double E) (v : Vertex Bool E)
    (hv : Function.Injective (view v ∘ t)) :
    treeSum f t = orientation v.1 * f (view v ∘ t) := by
  rw [tree_formula hn ha t (s := {v}) (fun u hu => mem_singleton.mpr (unique_view hn hu hv))]
  simp

theorem tree_bound (hn : 3 ≤ n) (ha : alt f) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ t, |f t| ≤ D) (t) : |treeSum f t| ≤ D := by
  by_cases h : ∃ v, Function.Injective (view v ∘ t)
  · obtain ⟨v,hv⟩ := h
    rw [tree_value hn ha t v hv,abs_mul,show |orientation v.1| = 1 by cases v.1 <;> simp [orientation],one_mul]
    exact hb _
  rw [tree_formula hn ha t (s := ∅) (fun u hu => False.elim (h ⟨u,hu⟩))]
  simpa

theorem alt_tree (ha : alt f) : alt (treeSum f) := by
  intro t σ
  unfold treeSum
  rw [mul_finsum]
  apply congrArg finsum
  funext v
  rw [← Function.comp_assoc,ha,mul_left_comm]

theorem on_edge (hn : 3 ≤ n) (ha : alt f) (hi : invariant f)
    (t : Fin n → E) (i : Bool) :
    treeSum f (inc i ∘ t) = orientation i * f t := by
  by_cases ht : Function.Injective t
  · obtain ⟨a,hv⟩ := vertex_view i (1:Double E)
    have h : view (vertex i 1) ∘ (inc i ∘ t) = fun k => a * t k := by
      funext k
      simp [hv,proj_inc]
    have hin : Function.Injective (view (vertex i 1) ∘ (inc i ∘ t)) := by
      rw [h];exact fun _ _ he => ht (mul_left_cancel he)
    rw [tree_value hn ha _ _ hin,h,hi]
    rfl
  · have hh : f t = 0 := by_contra (fun he => ht (ha.no_repeat _ he))
    have hg : treeSum f (inc i ∘ t) = 0 := by_contra
      (fun he => ht (Function.Injective.of_comp ((alt_tree ha).no_repeat _ he)))
    rw [hh,hg,mul_zero]

theorem d_tree (hn : 3 ≤ n) (ha : alt f) : d (treeSum f) = treeSum (d f) := by
  funext t
  let A := {v : Vertex Bool E | Function.Injective (view v ∘ t)}
  let B := fun i => {v : Vertex Bool E | Function.Injective (view v ∘ face t i)}
  have h : (A ∪ ⋃ i, B i).Finite :=
    (finite_views (by omega) t).union (Set.finite_iUnion (fun _ => finite_views hn _))
  let s := h.toFinset
  have he (i) : treeSum f (face t i) = ∑ v ∈ s, orientation v.1 * f (view v ∘ face t i) :=
    tree_formula hn ha _ (fun v hv => h.mem_toFinset.mpr (.inr (Set.mem_iUnion.mpr ⟨i,hv⟩)))
  have ha' : alt (d f) := by
    cases n with
    | zero => omega
    | succ k => exact ha.diff
  rw [tree_formula (by omega) ha' t (s := s) (fun v hv => h.mem_toFinset.mpr (.inl hv))]
  unfold d
  simp only [he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end ZeroSeminorm.Diagonal
