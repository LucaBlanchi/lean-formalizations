module

public import Matrices.QuarticReducible
public import Matrices.QuarticTheta
public import Matrices.PrescribedModel
public import Matrices.RationalFactorIntegral
public import Matrices.FactorCoefficientBound

@[expose] public section

namespace Matrices
open Polynomial Finset
noncomputable section

theorem integerCharpoly_bound {n : ℕ} (hu : Prescribed.UniformBound n) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare n),
      (∀ A ∈ s, IntEntryBound T A) →
      (s.card : ℝ) ≤ ((s.image Matrix.charpoly).card : ℝ) *
        (C * T^((n:ℝ)*(n-1)/2+ε)) := by
  obtain ⟨C,hC,h⟩ := hu ε he
  refine ⟨C,hC,?_⟩
  intro T ht s hs
  have hh (f : ℤ[X]) (hf : f ∈ s.image Matrix.charpoly) :
      ((s.filter (fun A => A.charpoly = f)).card : ℝ) ≤ C * T^((n:ℝ)*(n-1)/2+ε) := by
    obtain ⟨B,_,rfl⟩ := mem_image.mp hf
    apply le_trans _ (h B.charpoly B.charpoly_monic (by simp) ht)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun A => A.map (Int.castRingHom ℚ))
    · intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      exact mem_family.mpr ⟨⟨fun i j => ⟨A i j,rfl,hs _ ha i j⟩,fun h => nomatch h⟩,
        by rw [Matrix.charpoly_map,hb]⟩
    · intro A _ B _ hab
      ext i j
      exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)
  have heq := sum_fiberwise_of_maps_to (s := s) (t := s.image Matrix.charpoly)
    (g := Matrix.charpoly) (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at heq
  rw [← heq,← nsmul_eq_mul,← Finset.sum_const]
  exact sum_le_sum hh

def quarticSquareBox (T : ℝ) := intInterval (4096*T^2) ×ˢ intInterval (4096*T)

def quarticSquarePoly (p : ℤ × ℤ) := (C p.1 + C p.2 * X + X^2)^2

theorem quarticSquare_image {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) (hs : QuarticSquare (A.map (Int.castRingHom ℚ)).charpoly) :
    A.charpoly ∈ (quarticSquareBox T).image quarticSquarePoly := by
  obtain ⟨f,hf,hd,he⟩ := hs
  obtain ⟨F,hF,hdiv,hm,hdeg⟩ := rational_charpoly_factor_integral (A := A) hf
    (by rw [he,sq];exact dvd_mul_right _ _)
  rw [hd] at hdeg
  have hc := factor_coefficient_bound ht hb hF hdiv
  refine mem_image.mpr ⟨(F.coeff 0,F.coeff 1),mem_product.mpr ⟨mem_intInterval.mpr ?_,
    mem_intInterval.mpr ?_⟩,?_⟩
  · have hh := hc 0
    norm_num [hdeg] at hh
    exact hh
  · have hh := hc 1
    norm_num [hdeg] at hh
    exact hh
  · have hx : F = C (F.coeff 0) + C (F.coeff 1) * X + X^2 := by
      have hh := F.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
      have h₂ : F.coeff 2 = 1 := hdeg ▸ hF.coeff_natDegree
      simpa [Finset.sum_range_succ,h₂] using hh
    unfold quarticSquarePoly
    dsimp only
    rw [← hx]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow,hm,← he,Matrix.charpoly_map]

theorem quarticSquare_count (hu : Prescribed.UniformBound 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ QuarticSquare (A.map (Int.castRingHom ℚ)).charpoly) →
      (s.card : ℝ) ≤ C*T^10 := by
  obtain ⟨C,hc,h⟩ := integerCharpoly_bound hu (show (0:ℝ)<1 by norm_num)
  refine ⟨3*4096*(3*4096)*C,by positivity,?_⟩
  intro T ht s hs
  have hs' : s.image Matrix.charpoly ⊆ (quarticSquareBox T).image quarticSquarePoly := by
    intro f hf
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    exact quarticSquare_image (by linarith) (hs A ha).1 (hs A ha).2
  have hh := h ht s (fun A ha => (hs A ha).1)
  rw [show ((4:ℕ):ℝ)*(((4:ℕ):ℝ)-1)/2+1 = (7:ℕ) by norm_num,Real.rpow_natCast] at hh
  have hcard := (card_le_card hs').trans card_image_le
  rw [quarticSquareBox,card_product] at hcard
  have hm := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_mul] at hm
  have h₀ := (intInterval_card_bound (show 1 ≤ 4096*T^2 by nlinarith)).2
  have h₁ := (intInterval_card_bound (show 1 ≤ 4096*T by linarith)).2
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul h₀ h₁ (by positivity) (by positivity))) (by positivity)).trans_eq ?_)
  ring

end
end Matrices
