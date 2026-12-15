module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Matrices.ResidueInterval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic

@[expose] public section


namespace Matrices
open Finset Matrix

/-- The frequency of one matrix residue is bounded entry by entry. -/
theorem matrix_residue_box_card {α β : Type*} [Fintype α] [Fintype β] (q : ℕ) (hq : 0 < q)
    (r : Matrix α β (ZMod q)) (s : Finset (Matrix α β ℤ))
    (R : α → β → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ R i j)
    (hr : ∀ A ∈ s, A.map (Int.castRingHom (ZMod q)) = r) :
    (s.card : ℝ) ≤ ∏ i, ∏ j, (1+2*R i j/q) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let t (i : α) (j : β) : Finset ℤ := s.image fun A => A i j
  let F : s → ((i : α) → (j : β) → t i j) := fun A i j =>
    ⟨A.val i j,mem_image.mpr ⟨A.val,A.property,rfl⟩⟩
  have hi : Function.Injective F := by
    intro A B he
    apply Subtype.ext
    ext i j
    exact congrArg (fun f => (f i j).val) he
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Fintype.card_le_of_injective F hi)
  simp only [Fintype.card_coe,Fintype.card_pi,Nat.cast_prod] at hc
  refine hc.trans ?_
  apply prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => Nat.cast_nonneg _)
  intro i _
  apply prod_le_prod₀ (fun j _ => Nat.cast_nonneg _)
  intro j _
  apply int_residue_card_le (t i j) q hq ((r i j).val : ℤ) (hR i j)
  · intro z hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hz
    exact hs A hA i j
  · intro z hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hz
    have he := congrArg (fun M => M i j) (hr A hA)
    change (A i j : ZMod q) = r i j at he
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using he

/-- Any allowed set of matrix residues has its expected density up to a dimension constant. -/
theorem matrix_residue_family_card {α β : Type*} [Fintype α] [Fintype β] (q : ℕ) (hq : 0 < q)
    (a : Finset (Matrix α β (ZMod q)))
    (s : Finset (Matrix α β ℤ))
    (R : α → β → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ R i j)
    (hr : ∀ A ∈ s, A.map (Int.castRingHom (ZMod q)) ∈ a) :
    (s.card : ℝ) ≤ a.card * (∏ i, ∏ j, (1+2*R i j/q)) := by
  classical
  have he := card_eq_sum_card_fiberwise hr
  rw [he,Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ a, (∏ i, ∏ j, (1+2*R i j/q)) := by
      apply sum_le_sum
      intro r _
      apply matrix_residue_box_card q hq r _ R hR
      · intro A hA
        exact hs A (mem_filter.mp hA).1
      · intro A hA
        exact (mem_filter.mp hA).2
    _ = _ := by simp

/-- When every radius exceeds the modulus, the residue proportion is uniform. -/
theorem matrix_residue_density_bound {α β : Type*} [Fintype α] [Fintype β] (q : ℕ) (hq : 0 < q)
    (a : Finset (Matrix α β (ZMod q)))
    (s : Finset (Matrix α β ℤ))
    (R : α → β → ℝ) (hR : ∀ i j, (q:ℝ) ≤ R i j)
    (hs : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ R i j)
    (hr : ∀ A ∈ s, A.map (Int.castRingHom (ZMod q)) ∈ a) :
    (s.card : ℝ) ≤ ((a.card : ℝ)/q^((Fintype.card α*Fintype.card β))) * 3^((Fintype.card α*Fintype.card β)) * ∏ i, ∏ j, R i j := by
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have h0 (i j) : 0 ≤ R i j := hqr.le.trans (hR i j)
  have hc := matrix_residue_family_card q hq a s R h0 hs hr
  have hp : (∏ i, ∏ j, (1+2*R i j/q)) ≤ ∏ i, ∏ j, (3*R i j/q) := by
    apply prod_le_prod₀ (fun i _ => prod_nonneg fun j _ =>
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two (h0 i j)) hqr.le))
    intro i _
    apply prod_le_prod₀ (fun j _ =>
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two (h0 i j)) hqr.le))
    intro j _
    apply (le_div_iff₀ hqr).mpr
    rw [add_mul,div_mul_cancel₀ _ hqr.ne']
    linarith [hR i j]
  refine hc.trans ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,
    ← pow_mul,Nat.mul_comm]
  ring

end Matrices
