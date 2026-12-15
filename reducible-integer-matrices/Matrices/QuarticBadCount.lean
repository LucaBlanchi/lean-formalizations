module

public import Matrices.QuarticInvariants

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section

def quarticInvariantBox (T : ℝ) :=
  intInterval (4*T) ×ˢ intInterval (16777216*T^2)

theorem quarticBad_charpoly_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ CenteredEven A ∧ QuarticInvariantBad (quarticB A) (quarticD A)) →
      ((s.image Matrix.charpoly).card : ℝ) ≤ C*T^5 := by
  obtain ⟨C,hC,h⟩ := quartic_invariant_fiber (show (1:ℝ) ≤ 16777216 by norm_num)
  refine ⟨12*(3*16777216)*C,by positivity,?_⟩
  intro T ht s hs
  let U := s.image Matrix.charpoly
  have he (f : U) : ∃ A ∈ s, A.charpoly = f.val := mem_image.mp f.property
  choose A ha he using he
  let F (f : U) := ((A f).trace, quarticB (A f))
  have hh (f : U) := centeredEven_coeff_bound (by linarith : 0 ≤ T) (hs _ (ha f)).1
  have hu (f : U) (_ : f ∈ univ) : F f ∈ quarticInvariantBox T :=
    mem_product.mpr ⟨mem_intInterval.mpr (quartic_trace_le (hs _ (ha f)).1),
      mem_intInterval.mpr (hh f).1⟩
  have hb (p : ℤ × ℤ) (hp : p ∈ quarticInvariantBox T) :
      ((univ.filter (fun f => F f = p)).card : ℝ) ≤ C*T^2 := by
    let V := univ.filter (fun f => F f = p)
    have hv (f) (hf : f ∈ V) : F f = p := (mem_filter.mp hf).2
    have hi : Set.InjOn (fun f => quarticD (A f)) (V : Set U) := by
      intro f hf g hg hd
      have heq := (hv f hf).trans (hv g hg).symm
      exact Subtype.ext ((he f).symm.trans ((centeredEven_same_poly (hs _ (ha f)).2.1
        (hs _ (ha g)).2.1 (congrArg Prod.fst heq) (congrArg Prod.snd heq) hd).trans (he g)))
    change (V.card : ℝ) ≤ _
    rw [← card_image_of_injOn hi]
    apply h (by linarith) (mem_intInterval.mp (mem_product.mp hp).2)
    intro d hd
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
    exact ⟨(hh f).2,(hv f hf) ▸ (hs _ (ha f)).2.2⟩
  have hsum := Finset.sum_fiberwise_of_maps_to (s := univ) (t := quarticInvariantBox T)
    (g := F) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe] at hsum
  change (U.card : ℝ) ≤ _
  rw [← hsum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,quarticInvariantBox,card_product,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ 16777216*T^2 by nlinarith)).2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity)).trans_eq (by ring)

theorem quarticBad_size (hu : Prescribed.UniformBound 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ CenteredEven A ∧ QuarticInvariantBad (quarticB A) (quarticD A)) →
      (s.card : ℝ) ≤ C*T^12 := by
  obtain ⟨C,hC,h⟩ := quarticBad_charpoly_count
  obtain ⟨D,hD,hd⟩ := integerCharpoly_bound hu (show (0:ℝ)<1 by norm_num)
  refine ⟨C*D,by positivity,?_⟩
  intro T ht s hs
  have hh := hd ht s (fun A hA => (hs A hA).1)
  rw [show ((4:ℕ):ℝ)*(((4:ℕ):ℝ)-1)/2+1 = (7:ℕ) by norm_num,Real.rpow_natCast] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (h ht s hs) (by positivity)).trans_eq (by ring))

end
end Matrices
