module

public import Proofs.Ordinary

@[expose] public section

namespace ZeroSeminorm.Family

open Diagonal Finset
open scoped Classical
noncomputable section

variable {E ι : Type} [Group E] {n : ℕ} {f : ι → C E n}

def total (r : ι → ℝ) (f : ι → C E n) : C (Multiple ι E) n :=
  fun t => ∑ᶠ v, r v.1 * f v.1 (view v ∘ t)

theorem formula (r : ι → ℝ) (ha : ∀ i, alt (f i)) (t : Fin n → Multiple ι E)
    {s : Finset (Vertex ι E)} (hs : ∀ v, Function.Injective (view v ∘ t) → v ∈ s) :
    total r f t = ∑ v ∈ s, r v.1 * f v.1 (view v ∘ t) := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  exact hs v ((ha _).no_repeat _ (right_ne_zero_of_mul hv))

theorem single (hn : 3 ≤ n) (r : ι → ℝ) (ha : ∀ i, alt (f i)) (t : Fin n → Multiple ι E)
    (v : Vertex ι E) (hv : Function.Injective (view v ∘ t)) :
    total r f t = r v.1 * f v.1 (view v ∘ t) := by
  rw [formula r ha t (s:={v}) (fun u hu => mem_singleton.mpr (unique_view hn hu hv))]
  simp

theorem bound (hn : 3 ≤ n) {r : ι → ℝ} (ha : ∀ i, alt (f i)) {D : ℝ} (hd : 0 ≤ D)
    (hr : ∀ i, |r i| ≤ D) (hb : ∀ i t, |f i t| ≤ 1) (t) :
    |total r f t| ≤ D := by
  by_cases h : ∃ v, Function.Injective (view v ∘ t)
  · obtain ⟨v,hv⟩ := h
    rw [single hn r ha t v hv,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _ _)).trans (hr _)
  rw [formula r ha t (s:=∅) (fun u hu => False.elim (h ⟨u,hu⟩))]
  simpa

theorem alternating (r : ι → ℝ) (ha : ∀ i, alt (f i)) : alt (total r f) := by
  intro t σ
  unfold total
  rw [mul_finsum]
  exact finsum_congr fun v => by rw [← Function.comp_assoc,ha _,mul_left_comm]

theorem on_edge (hn : 3 ≤ n) (r : ι → ℝ) (ha : ∀ i, alt (f i)) (hi : ∀ i, invariant (f i))
    (t : Fin n → E) (i : ι) : total r f (inc i ∘ t) = r i * f i t := by
  by_cases ht : Function.Injective t
  · obtain ⟨a,hv⟩ := vertex_view i (1:Multiple ι E)
    have h : view (vertex i 1) ∘ (inc i ∘ t) = fun k => a * t k := by
      funext k
      simp [hv,proj_inc]
    have hin : Function.Injective (view (vertex i 1) ∘ (inc i ∘ t)) := by
      rw [h];exact fun _ _ he => ht (mul_left_cancel he)
    rw [single hn r ha _ _ hin,h,hi _]
    rfl
  · have hh : f i t = 0 := by_contra (fun he => ht ((ha _).no_repeat _ he))
    have hg : total r f (inc i ∘ t) = 0 := by_contra
      (fun he => ht (Function.Injective.of_comp ((alternating r ha).no_repeat _ he)))
    rw [hh,hg,mul_zero]

theorem differential (hn : 3 ≤ n) (r : ι → ℝ) (ha : ∀ i, alt (f i)) :
    d (total r f) = total r (d ∘ f) := by
  funext t
  let A := {v : Vertex ι E | Function.Injective (view v ∘ t)}
  let B := fun i => {v : Vertex ι E | Function.Injective (view v ∘ face t i)}
  have h : (A ∪ ⋃ i, B i).Finite :=
    (finite_views (by omega) t).union (Set.finite_iUnion (fun _ => finite_views hn _))
  let s := h.toFinset
  have he (i) : total r f (face t i) = ∑ v ∈ s, r v.1 * f v.1 (view v ∘ face t i) :=
    formula r ha _ (fun v hv => h.mem_toFinset.mpr (.inr (Set.mem_iUnion.mpr ⟨i,hv⟩)))
  have ha' (i : ι) : alt ((d ∘ f) i) := by
    cases n with
    | zero => omega
    | succ k => exact (ha i).diff
  rw [formula r ha' t (s := s) (fun v hv => h.mem_toFinset.mpr (.inl hv))]
  simp only [Function.comp_apply,d,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem inv (r : ι → ℝ) (hi : ∀ i, invariant (f i)) : invariant (total r f) := by
  intro g t
  unfold total
  symm
  apply finsum_eq_of_bijective (move g) (move g).bijective
  intro v
  rw [move_vertex]
  obtain ⟨a,ha⟩ := vertex_view v.1 (g * repr v)
  have he : view (vertex v.1 (g*repr v)) ∘ (fun k => g*t k) =
      fun k => a * (view v ∘ t) k := by
    funext k
    rw [Function.comp_apply,ha,mul_inv_rev,mul_assoc,inv_mul_cancel_left];rfl
  rw [he,hi _]
  rfl

theorem linear (hn : 3 ≤ n) (r s : ι → ℝ) (ha : ∀ i, alt (f i)) (a : ℝ) :
    total (a • r + s) f = a • total r f + total s f := by
  funext t
  have H (v) (hv : Function.Injective (view v ∘ t)) :
      v ∈ (finite_views hn t).toFinset := Set.Finite.mem_toFinset _ |>.mpr hv
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,formula _ ha _ H,formula _ ha _ H,
    formula _ ha _ H,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [add_mul,mul_assoc]

end
end ZeroSeminorm.Family
