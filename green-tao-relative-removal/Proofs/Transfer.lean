module
public import Proofs.RealAverage
public import Proofs.Slice
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
open Finset
open scoped BigOperators
namespace SimplexRemoval.AP
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R] [DecidableEq R]

attribute [local instance] SimplexRemoval.realCharZero in
def Removal (c : J → R) (ν : R → ℝ) (M γ : ℝ) : Prop :=
  ∀ (A : Set R) (q : (J → R) → ℝ), (∀ x, 0 ≤ q x) → (𝔼 x, q x) = 1 →
    OnFaces c A q → Marginals c ν M q →
    γ ≤ 𝔼 x, ∏ i, A.indicator ν (form c i x)

theorem transfer_ap {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {δ γ : ℝ} (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) (ht : (𝔼 a, ν a) ≤ 2)
    (remove : Removal c ν (1/(δ/2)) γ) :
    (δ/4)^Fintype.card J * γ ≤ 𝔼 a, 𝔼 d, ∏ k, f (a + c k * d) := by
  classical
  let A := {a | δ/4 * ν a ≤ f a}
  let g := A.indicator ν
  have hn (a) := (hf a).trans (hν a)
  have hg (a) : 0 ≤ g a := by by_cases h : a ∈ A <;> simp [g,h,hn]
  have bound (a) : g a ≤ ν a := by
    by_cases h : a ∈ A <;> simp [g,h,hn]
  have major (a) : f a ≤ g a + δ/4 * ν a := by
    by_cases h : a ∈ A
    · simpa [g,h] using (hν a).trans (le_add_of_nonneg_right
        (mul_nonneg (show 0 ≤ δ/4 by positivity) (hn a)))
    · have h' : ¬δ/4 * ν a ≤ f a := h
      simpa [g,h] using (le_of_not_ge h')
  have lower : δ/2 ≤ 𝔼 a, g a := by
    have e := hav.trans (expect_le_expect (fun a _ => major a))
    rw [expect_add_distrib,← mul_expect] at e
    nlinarith
  obtain ⟨p,m,s,t⟩ := probability hc hg bound
    (A := A) (fun a ne => by by_contra h; exact ne (by simp [g,h]))
    (by positivity) lower
  have h := remove A _ p m s t
  rw [← pair_uniform hc (fun a d => ∏ k, f (a + c k * d))]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro k _
    exact mul_nonneg (by positivity) (hg _)
  · intro k _
    rw [mul_neg,← sub_eq_add_neg]
    change δ/4 * g (form c k x) ≤ f (form c k x)
    by_cases hk : form c k x ∈ A
    · rw [show g (form c k x) = ν (form c k x) from Set.indicator_of_mem hk _]
      exact hk
    · simp [g,hk,hf]

/-- The diagonal can be removed using only its actual contribution. -/
theorem progressions {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {δ γ : ℝ} (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) (ht : (𝔼 a, ν a) ≤ 2)
    (remove : Removal c ν (1/(δ/2)) γ)
    (diag : (𝔼 a, f a ^ Fintype.card J / Fintype.card R) < (δ/4)^Fintype.card J * γ) :
    ∃ a d, d ≠ (0 : R) ∧ ∀ k, 0 < f (a + c k * d) := by
  classical
  by_contra! h
  have contra := diag.trans_le (transfer_ap hc hf hν hδ hav ht remove)
  apply (not_le_of_gt contra)
  apply expect_le_expect
  intro a _
  have e (d : R) : (∏ k, f (a + c k * d)) = if d = 0 then f a ^ Fintype.card J else 0 := by
    by_cases hd : d = 0
    · simp [hd]
    obtain ⟨k,hk⟩ := h a d hd
    rw [ite_eq_right hd]
    exact prod_eq_zero (mem_univ k) (le_antisymm hk (hf _))
  simp only [e]
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq']
end SimplexRemoval.AP
