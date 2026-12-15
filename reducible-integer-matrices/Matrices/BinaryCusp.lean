module

public import Matrices.BinaryCylinder
public import Mathlib.Tactic.FieldSimp

@[expose] public section


namespace Matrices
open Real Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def binaryCost (n : ℕ) : ℝ := 5^n * (2*n+1 : ℝ) * 6^(n-1)

theorem binaryCost_pos (n : ℕ) : 0 < binaryCost n := by unfold binaryCost; positivity

theorem binary_shell_card (s : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    {R X : ℝ} (hr : 1 ≤ R) (hX : 0 ≤ X)
    (hu : ∀ p ∈ s, p.1 ∈ euclideanIntegerLattice n ∧ p.2 ∈ euclideanIntegerLattice n ∧
      BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ X ∧ R ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2*R) :
    (s.card : ℝ) ≤ binaryCost n * X^(n-1) * R^2 := by
  classical
  let t := s.image Prod.fst
  have ht (u) (h : u ∈ t) :
      u ∈ euclideanIntegerLattice n ∧ R ≤ ‖u‖ ∧ ‖u‖ ≤ 2*R := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hu _ hp).1,(hu _ hp).2.2.2.2⟩
  have hb : (t.card : ℝ) ≤ (5*R)^n := by
    rw [← Fintype.card_coe]
    exact binary_first_card (fun i : t => i.val) Subtype.val_injective
      (fun i => (ht _ i.property).1) hr (fun i => (ht _ i.property).2.2)
  let c := ((2*n+1 : ℝ)*R) * (6*X/R)^(n-1)
  have he (u) (h : u ∈ t) : ((s.filter fun p => p.1 = u).card : ℝ) ≤ c := by
    let f := s.filter fun p => p.1 = u
    have hf (p : f) := Finset.mem_filter.mp p.property
    have hi : Function.Injective (fun p : f => p.val.2) := by
      intro p q hpq
      exact Subtype.ext (Prod.ext ((hf p).2.trans (hf q).2.symm) hpq)
    rw [← Fintype.card_coe]
    refine binary_second_card u _ hi (fun p => (hu _ (hf p).1).2.1) hr hX (ht u h).2.1
      (ht u h).2.2 ?_ ?_
    · intro p
      rw [← (hf p).2]
      exact (hu _ (hf p).1).2.2.1
    · intro p
      rw [← (hf p).2]
      exact (hu _ (hf p).1).2.2.2.1
  have hp := zero_lt_one.trans_le hr
  have hh := Finset.sum_le_sum he
  rw [← Nat.cast_sum,Finset.sum_const,nsmul_eq_mul] at hh
  have hsum : (∑ u ∈ t, (s.filter fun p => p.1 = u).card) = s.card := by
    simpa using Finset.sum_fiberwise_of_maps_to (s := s) (t := t)
      (fun _ hi => Finset.mem_image_of_mem Prod.fst hi) (fun _ => (1:ℕ))
  rw [hsum] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hb (show 0 ≤ c by unfold c; positivity)).trans_eq ?_)
  unfold binaryCost c
  rw [mul_pow,div_pow,mul_pow,show R^n = R^(n-1)*R by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos n)]]
  field_simp
theorem binary_radius_card (s : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    {R X : ℝ} (hX : 0 ≤ X)
    (hu : ∀ p ∈ s, p.1 ∈ euclideanIntegerLattice n ∧ p.2 ∈ euclideanIntegerLattice n ∧
      BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ X ∧ ‖p.1‖ ≤ R) :
    (s.card : ℝ) ≤ binaryCost n * X^(n-1) * R^2 := by
  classical
  have hc := binaryCost_pos n
  induction ha : ⌊R⌋₊ using Nat.strong_induction_on generalizing s R with
  | h a ih =>
    have hh (p) (hp : p ∈ s) : 1 ≤ ‖p.1‖ :=
      euclidean_integer_minimum (hu p hp).1 (hu p hp).2.2.1.nz
    rcases lt_or_ge R 1 with h|h
    · have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun p hp => h.not_ge ((hh p hp).trans (hu p hp).2.2.2.2)
      rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
    rcases le_or_gt R 2 with ht|ht
    · apply (binary_shell_card s (R := 1) le_rfl hX ?_).trans
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h _) (by positivity)
      · intro p hp
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu p hp
        exact ⟨h₁,h₂,h₃,h₄,hh p hp,by linarith⟩
    have hl : ⌊R/2⌋₊ < a := by
      have h₁ := Nat.floor_le (show 0 ≤ R/2 by linarith)
      have h₂ := Nat.lt_floor_add_one R
      rw [ha] at h₂
      exact_mod_cast (show (⌊R/2⌋₊ : ℝ) < a by linarith)
    have h₁ := ih _ hl (s.filter fun p => ‖p.1‖ ≤ R/2) (R := R/2) (by
      intro p hp
      obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hu p hp
      exact ⟨h₁,h₂,h₃,h₄,hr⟩) rfl
    have h₂ := binary_shell_card (s.filter fun p => ¬ ‖p.1‖ ≤ R/2) (R := R/2)
      (by linarith) hX (by
        intro p hp
        obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu p hp
        exact ⟨h₁,h₂,h₃,h₄,by linarith,by linarith⟩)
    have h₃ := add_le_add h₁ h₂
    rw [← Nat.cast_add,Finset.card_filter_add_card_filter_not] at h₃
    linarith [show 0 ≤ binaryCost n * X^(n-1) * R^2 by positivity]

theorem binary_cusp_card (s : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (hu : ∀ p ∈ s, p.1 ∈ euclideanIntegerLattice n ∧ p.2 ∈ euclideanIntegerLattice n ∧
      BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ X ∧ Y*‖p.1‖^2 ≤ binaryArea p.1 p.2) :
    (s.card : ℝ) ≤ binaryCost n * X^n / Y := by
  apply (binary_radius_card s (R := √(X/Y)) hX ?_).trans_eq
  · rw [Real.sq_sqrt (div_nonneg hX hY.le),← mul_div_assoc,mul_assoc,← pow_succ,
      Nat.sub_add_cancel (NeZero.pos n)]
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu p hp
    refine ⟨h₁,h₂,h₃,h₄,Real.le_sqrt_of_sq_le ?_⟩
    rw [le_div_iff₀ hY,mul_comm]
    exact h₅.trans h₄

end
end Matrices
