module

public import Proofs.Geo.SliceBounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Minor bounds for matrices of triangle relations. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {J G : Type} {s : ℕ}

/-- Partial point masses, with the missing point representing zero. -/
def spike (c : Fin n → G) (x : Option G) (i : Fin n) : ℤ := if some (c i) = x then 1 else 0

def Simple (c : Fin n → G) (u : Fin n → ℤ) := ∃ x y, u = spike c x - spike c y

lemma simple_unique {c : Fin n → G} (hc : Function.Injective c)
    {u : Fin n → ℤ} (e : Simple c u) (v : ∑ i, u i ≠ 0) :
    ∃ i, |u i| = 1 ∧ ∀ j, j ≠ i → u j = 0 := by
  obtain ⟨x,y,rfl⟩ := e
  have t (x : Option G) : spike c x = 0 ∨ ∃ i, spike c x = Pi.single i 1 := by
    by_cases h : ∃ i, some (c i) = x
    · obtain ⟨i,rfl⟩ := h
      right
      exact ⟨i,by ext j;simp [spike,hc.eq_iff,Pi.single_apply,eq_comm]⟩
    left
    push Not at h
    ext j
    simp [spike,h j]
  rcases t x with h|⟨i,h⟩ <;> rcases t y with k|⟨j,k⟩ <;>
    simp [h,k,sum_sub_distrib,Pi.single_apply] at v ⊢
  · exact ⟨j,by simp,fun _ e => by simp [e]⟩
  exact ⟨i,by simp,fun _ e => by simp [e]⟩

lemma simple_det (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → G) (hc : Function.Injective c)
    (e : ∀ i, Simple c (M i)) : |M.det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : M.det = 0
    · simp [h]
    have w : ∃ i, ∑ j, M i j ≠ 0 := by
      by_contra! p
      have t : M *ᵥ (fun _ => 1) = 0 := funext fun i => by simp [mulVec,dotProduct,p]
      have g := eq_zero_of_mulVec_eq_zero h t
      simpa using congrFun g 0
    obtain ⟨i,hi⟩ := w
    obtain ⟨j,q,f⟩ := simple_unique hc (e i) hi
    rw [det_succ_row M i,sum_eq_single j,abs_mul,abs_mul,q,abs_pow,abs_neg,abs_one,one_pow,
      one_mul,one_mul]
    · refine ih _ (c ∘ j.succAbove) (hc.comp Fin.succAbove_right_injective) ?_
      intro l
      obtain ⟨x,y,z⟩ := e (i.succAbove l)
      exact ⟨x,y,funext fun a => congrFun z (j.succAbove a)⟩
    · intro k _ h
      rw [f k h,mul_zero,zero_mul]
    simp

def Double (c : Fin n → G) (u : Fin n → ℤ) := ∃ x y, Simple c x ∧ Simple c y ∧ u = x + y

lemma det_bound_aux (c : Fin n → G) (hc : Function.Injective c) (S : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) (u : ∀ i ∈ S, Double c (M i))
    (v : ∀ i ∉ S, Simple c (M i)) : |M.det| ≤ 2^S.card := by
  induction S using Finset.induction_on generalizing M with
  | empty => simpa using simple_det M c hc (fun i => v i (by simp))
  | @insert i S hi ih =>
    obtain ⟨x,y,hx,hy,e⟩ := u i (mem_insert_self _ _)
    have t (a : Fin n → ℤ) (ha : Simple c a) : |(M.updateRow i a).det| ≤ 2^S.card := by
      apply ih
      · intro j hj
        have h : j ≠ i := ne_of_mem_of_not_mem hj hi
        rw [updateRow_ne h]
        exact u _ (mem_insert_of_mem hj)
      intro j hj
      by_cases h : j = i
      · subst j; simpa
      rw [updateRow_ne h]
      exact v _ (by simp [h,hj])
    have b : M.det = (M.updateRow i x).det + (M.updateRow i y).det := by
      rw [←det_updateRow_add,←e,updateRow_eq_self]
    rw [b,card_insert_of_notMem hi,pow_succ,mul_two]
    exact (abs_add_le _ _).trans (add_le_add (t x hx) (t y hy))

lemma det_bound (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → G)
    (hc : Function.Injective c) (u : ∀ i, Double c (M i)) : |M.det| ≤ 2^n := by
  simpa using det_bound_aux c hc univ M (fun i _ => u i) (by simp)

end CyclicBar.Geo
