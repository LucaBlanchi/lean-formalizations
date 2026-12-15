module

public import Matrices.QuarticDivisors
public import Matrices.QuarticResolvent

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

def pairBox (T : ℝ) :=
  intInterval (4*T) ×ˢ intInterval (16777216*T^2) ×ˢ intInterval (16777216*T^3)

theorem paired_charpoly_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset (IntSquare 4),
      (∀ A ∈ s, IntEntryBound T A ∧ ¬CenteredEven A ∧ Paired (quarticB A) (quarticC A) (quarticD A)) →
      ((s.image Matrix.charpoly).card : ℝ) ≤ C*T^6*T^ε := by
  obtain ⟨C,hC,h⟩ := divisor_count_subpower 6 (show (0:ℝ) ≤ 16777216^2 by norm_num) he
  refine ⟨12*(3*16777216)*(3*16777216)*C*2,by positivity,?_⟩
  intro T ht s hs
  let U := s.image Matrix.charpoly
  have he' (f : U) : ∃ A ∈ s, A.charpoly = f.val := mem_image.mp f.property
  choose A ha he' using he'
  let F (f : U) := ((A f).trace, quarticB (A f),quarticC (A f))
  have hh (f : U) := coefficient_bounds (by linarith : 0 ≤ T) (hs _ (ha f)).1
  have hu (f : U) (_ : f ∈ univ) : F f ∈ pairBox T :=
    mem_product.mpr ⟨mem_intInterval.mpr (quartic_trace_le (hs _ (ha f)).1),
      mem_product.mpr ⟨mem_intInterval.mpr (hh f).1,mem_intInterval.mpr (hh f).2.1⟩⟩
  have hb (p : ℤ × ℤ × ℤ) (hp : p ∈ pairBox T) :
      ((univ.filter (fun f => F f = p)).card : ℝ) ≤ C*T^ε*2 := by
    let V := univ.filter (fun f => F f = p)
    have hv (f) (hf : f ∈ V) : F f = p := (mem_filter.mp hf).2
    have hi : Set.InjOn (fun f => quarticD (A f)) (V : Set U) := by
      intro f hf g hg hd
      have hh' := (hv f hf).trans (hv g hg).symm
      exact Subtype.ext ((he' f).symm.trans ((quartic_same_poly (congrArg Prod.fst hh')
        (congrArg (fun x => x.2.1) hh') (congrArg (fun x => x.2.2) hh') hd).trans (he' g)))
    change (V.card : ℝ) ≤ _
    obtain hV|⟨f,hf⟩ := V.eq_empty_or_nonempty
    · rw [hV,card_empty,Nat.cast_zero];positivity
    have hc : p.2.2 ≠ 0 := by
      intro hzero
      apply (hs _ (ha f)).2.1
      apply quarticC_zero
      exact (congrArg (fun x => x.2.2) (hv f hf)).trans hzero
    have hu' := mem_intInterval.mp (mem_product.mp (mem_product.mp hp).2).2
    have hm : (((p.2.2^2:ℤ).natAbs:ℕ):ℝ) ≤ 16777216^2*T^6 := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_pow,abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hu' 2).trans_eq (by ring)
    rw [← card_image_of_injOn hi]
    have hz := pairing_fiber (b := p.2.1) hc (V.image fun f => quarticD (A f)) (by
      intro d hd
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hd
      rw [← hv g hg]
      exact (hs _ (ha g)).2.2)
    have hR := Nat.cast_le (α := ℝ) |>.mpr hz
    rw [Nat.cast_mul,Nat.cast_ofNat] at hR
    exact hR.trans (mul_le_mul_of_nonneg_right
      (h (by linarith) (Int.natAbs_pos.mpr (pow_ne_zero _ hc)) hm) (by norm_num))
  have hsum := Finset.sum_fiberwise_of_maps_to (s := univ) (t := pairBox T)
    (g := F) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe] at hsum
  change (U.card : ℝ) ≤ _
  rw [← hsum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,pairBox,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ 16777216*T^2 by nlinarith)).2
  have h₃ := (intInterval_card_bound (show 1 ≤ 16777216*T^3 by
    linarith [one_le_pow₀ (show 1 ≤ T by linarith) (n := 3)])).2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity)
    (by positivity)) (by positivity) (by positivity)) (by positivity)).trans_eq (by ring)

end
end Matrices.Quartic
