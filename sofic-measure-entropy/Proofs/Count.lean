module

public import Proofs.Hamming

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {V A W M : Type} [Fintype V] [Fintype A] [Fintype W]
  [AddCommGroup M] [Module F M] [Finite M]

/-- At fixed true colours, changing at most j colours and violating at most
k checks of the affine system costs two Hamming-ball factors in the count. -/
theorem approximate (L : M →ₗ[F] Bits W) (x : V → A) (b : Bits W)
    (s : Finset ((V → A) × M)) (j k : ℕ)
    (h : ∀ a ∈ s, mismatch x a.1 ≤ j ∧ mismatch b (L a.2) ≤ k) :
    s.card ≤ 2 ^ Module.finrank F (LinearMap.ker L) *
      ((ball x j).card * (ball b k).card) := by
  let f : ((V → A) × M) → (V → A) × Bits W := fun a => (a.1,L a.2)
  let t := ball x j ×ˢ ball b k
  have he : t.card = _ := Finset.card_product (ball x j) (ball b k)
  rw [← he]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=f)
  · intro a ha
    simpa [f,t,ball] using h a ha
  intro z _
  by_cases hz : z.2 ∈ LinearMap.range L
  · rw [← cardinal_fiber L hz,← Fintype.card_coe (s.filter fun a => f a = z),← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun a => ⟨a.val.2,congrArg Prod.snd (mem_filter.mp a.property).2⟩) ?_
    intro a b e
    exact Subtype.ext (Prod.ext (congrArg (Prod.fst (β:=Bits W)) ((mem_filter.mp a.property).2.trans
      (mem_filter.mp b.property).2.symm)) (congrArg Subtype.val e))
  · have hn : ∀ a, f a ≠ z := fun a e => hz ⟨a.2,congrArg Prod.snd e⟩
    simp [hn]

theorem log_upper (L : M →ₗ[F] Bits W) (x : V → A) (b : Bits W)
    (s : Finset ((V → A) × M)) (j k : ℕ)
    (h : ∀ a ∈ s, mismatch x a.1 ≤ j ∧ mismatch b (L a.2) ≤ k)
    (hs : s.Nonempty) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) :
    Real.log s.card ≤ Module.finrank F (LinearMap.ker L) * Real.log 2 +
      ((Fintype.card V:ℝ) * (Fintype.card A * t) + Fintype.card W * (Fintype.card F * t)
        - (j+k:ℝ) * Real.log t) := by
  have hj : 0 < ((ball x j).card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (show (ball x j).Nonempty from ⟨x,by simp [ball,mismatch]⟩))
  have hk : 0 < ((ball b k).card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (show (ball b k).Nonempty from ⟨b,by simp [ball,mismatch]⟩))
  have hs' : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hl := Real.log_le_log hs' (Nat.cast_le (α:=ℝ) |>.mpr (approximate L x b s j k h))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hj.ne' hk.ne',Real.log_pow] at hl
  linarith [ball_bound x j t h0 h1,ball_bound b k t h0 h1]

end SoficEntropy
