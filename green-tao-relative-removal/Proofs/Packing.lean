module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
namespace SimplexRemoval
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]

/-- Load on each face under masses assigned to simplices. -/
noncomputable def load (π : I → X → Y) (w : X → ℝ) (i : I) (y : Y) :=
  ∑ x, if π i x = y then w x else 0

omit [Fintype I] [Fintype Y] in
theorem load_nonneg {π : I → X → Y} {w : X → ℝ} (h : ∀ x, 0 ≤ w x) (i : I) (y : Y) :
    0 ≤ load π w i y := by
  apply sum_nonneg
  intro x _
  split
  · exact h x
  · exact le_rfl

omit [Fintype I] in
theorem load_sum (π : I → X → Y) (w : X → ℝ) (i : I) :
    ∑ y, load π w i y = ∑ x, w x := by
  unfold load
  rw [sum_comm]
  simp

omit [Fintype I] [Fintype Y] in
theorem load_bump [DecidableEq X] (π : I → X → Y) (w : X → ℝ)
    (a : X) (s : ℝ) (i : I) (y : Y) :
    load π (fun x => w x + if x = a then s else 0) i y =
      load π w i y + if π i a = y then s else 0 := by
  unfold load
  have eq (x) : (if π i x = y then w x + if x = a then s else 0 else 0) =
      (if π i x = y then w x else 0) + if x = a then (if π i a = y then s else 0) else 0 := by
    by_cases h : x = a <;> simp [h]
    split <;> simp
  simp only [eq,sum_add_distrib]
  simp

omit [Fintype Y] in
/-- Process the simplices in any order, saturating at least one of the
faces of each. The residual capacity may be zero. -/
theorem packing [Nonempty I] (π : I → X → Y) (S : Finset X) (c : I → Y → ℝ)
    (hc : ∀ i y, 0 ≤ c i y) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x ∉ S, w x = 0) ∧
      (∀ i y, load π w i y ≤ c i y) ∧ ∀ x ∈ S, ∃ i, load π w i (π i x) = c i (π i x) := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => exact ⟨fun _ => 0,by simp,by simp,by simpa [load] using hc,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image univ (fun i => c i (π i a)) univ_nonempty
    let s := c i₀ (π i₀ a)
    let d := fun i y => c i y - if π i a = y then s else 0
    have hd (i y) : 0 ≤ d i y := by
      unfold d
      split
      · next h => subst y; exact sub_nonneg.mpr (hmin _ (mem_univ i))
      · simpa using hc i y
    obtain ⟨w,hw,hout,hload,hcover⟩ := ih d hd
    refine ⟨fun x => w x + if x = a then s else 0,?_,?_,?_,?_⟩
    · intro x
      exact add_nonneg (hw _) (by split; exact hc _ _; exact le_rfl)
    · intro x hx
      simp only [mem_insert,not_or] at hx
      simp [hx.1,hout _ hx.2]
    · intro i y
      rw [load_bump]
      exact le_sub_iff_add_le.mp (hload i y)
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · refine ⟨i₀,?_⟩
        rw [load_bump]
        have lo := load_nonneg (π := π) hw i₀ (π i₀ x)
        have hi := hload i₀ (π i₀ x)
        simp [d,s] at hi ⊢
        exact le_antisymm hi lo
      · obtain ⟨i,hi⟩ := hcover x hx
        refine ⟨i,?_⟩
        rw [load_bump,hi]
        exact sub_add_cancel _ _

end SimplexRemoval

namespace SimplexRemoval
open Finset
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]

/-- Either a cover of cost less than ε exists or a probability measure
on simplices has face marginals bounded by k/ε times the capacities. -/
theorem pack_or_cover [Nonempty I] (π : I → X → Y) (S : Finset X) (c : I → Y → ℝ)
    (hc : ∀ i y, 0 ≤ c i y) {ε : ℝ} (hε : 0 < ε) :
    (∃ B : I → Finset Y, (∀ x ∈ S, ∃ i, π i x ∈ B i) ∧ (∑ i, ∑ y ∈ B i, c i y) < ε) ∨
    (∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ (∀ x ∉ S, q x = 0) ∧ (∑ x, q x) = 1 ∧
        ∀ i y, load π q i y ≤ (Fintype.card I : ℝ) / ε * c i y) := by
  classical
  obtain ⟨w,hw,hout,hl,hcov⟩ := packing π S c hc
  let M := ∑ x, w x
  by_cases small : (Fintype.card I : ℝ)*M < ε
  · left
    let B := fun i => univ.filter fun y => load π w i y = c i y
    refine ⟨B,?_,lt_of_le_of_lt ?_ small⟩
    · intro x hx
      obtain ⟨i,hi⟩ := hcov x hx
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    · have h (i) : ∑ y ∈ B i, c i y ≤ M := by
        calc
          _ = ∑ y ∈ B i, load π w i y :=
            sum_congr rfl fun y hy => (mem_filter.mp hy).2.symm
          _ ≤ ∑ y, load π w i y :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => load_nonneg hw _ _
          _ = _ := load_sum _ _ _
      simpa using sum_le_sum (s := univ) (fun i _ => h i)
  · right
    have large := not_lt.mp small
    have hp : 0 < M := pos_of_mul_pos_right (hε.trans_le large) (by positivity)
    refine ⟨fun x => w x / M,fun x => div_nonneg (hw _) hp.le,
      fun x hx => by simp [hout x hx],?_,?_⟩
    · simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ hp.ne'
    · intro i y
      have eq : load π (fun x => w x / M) i y = load π w i y / M := by
        unfold load
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro x _
        split <;> simp [div_eq_mul_inv]
      rw [eq]
      apply le_trans (div_le_div_of_nonneg_right (hl i y) hp.le)
      have hd : 1/M ≤ (Fintype.card I : ℝ)/ε :=
        (div_le_div_iff₀ hp hε).mpr (by simpa using large)
      simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hd (hc i y)

end SimplexRemoval
