module

public import Matrices.CubicDiscriminant
public import Matrices.CubicSubpower
public import Matrices.QuarticTheta

@[expose] public section

namespace Matrices
open Polynomial Finset
noncomputable section

theorem cubic_invariants_inj {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = 3) (dg : g.natDegree = 3) (ht : f.coeff 2 = g.coeff 2)
    (hp : cubicP f = cubicP g) (hq : cubicQ f = cubicQ g) : f = g := by
  unfold cubicP at hp
  unfold cubicQ at hq
  rw [ht] at hp hq
  have h₁ : f.coeff 1 = g.coeff 1 := by linarith
  rw [h₁] at hq
  have h₀ : f.coeff 0 = g.coeff 0 := by linarith
  exact (cubic_expand hf df).trans (by rw [ht,h₁,h₀];exact (cubic_expand hg dg).symm)

theorem cubic_invariants_bound {T : ℝ} {f : ℤ[X]} (hf : weightedIntegral 3 T f) :
    |(f.coeff 2:ℝ)| ≤ 216*T ∧ |(cubicP f:ℝ)| ≤ 141912*T^2 := by
  have h₂ := hf.2.2 2
  have h₁ := hf.2.2 1
  norm_num at h₁ h₂
  refine ⟨h₂,?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hs
  unfold cubicP
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith [abs_le.mp h₁,sq_nonneg (f.coeff 2:ℝ)]

def cubicCodeBox (T : ℝ) :=
  intInterval (216*T) ×ˢ intInterval (141912*T^2)

theorem cubic_polynomial_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T → ∀ s : Finset ℤ[X],
      (∀ f ∈ s, weightedIntegral 3 T f ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
        ¬FullSymmetric 3 (f.map (Int.castRingHom ℚ))) →
      (s.card : ℝ) ≤ C*T^3*T^ε := by
  obtain ⟨C,hC,h⟩ := BinaryNorm.norm_equation_bound 27 (by decide) 6
    (show (0:ℝ) ≤ 4*141912^3 by norm_num) he
  refine ⟨3*216*(3*141912)*C,by positivity,?_⟩
  intro T ht s hs
  let F (f : ℤ[X]) := (f.coeff 2,cubicP f)
  have hu (f) (hf : f ∈ s) : F f ∈ cubicCodeBox T := by
    obtain ⟨h₁,h₂⟩ := cubic_invariants_bound (hs _ hf).1
    exact mem_product.mpr ⟨mem_intInterval.mpr h₁,mem_intInterval.mpr h₂⟩
  have hb (p : ℤ × ℤ) (hp : p ∈ cubicCodeBox T) :
      ((s.filter (fun f => F f = p)).card : ℝ) ≤ C*T^ε := by
    let V := s.filter (fun f => F f = p)
    have hv (f : V) : f.val.coeff 2 = p.1 ∧ cubicP f.val = p.2 :=
      Prod.mk.inj (mem_filter.mp f.property).2
    have hh (f : V) := hs f.val (mem_filter.mp f.property).1
    choose z hz using fun f : V => cubic_discriminant_square (hh f).1.1 (hh f).1.2.1
      (hh f).2.1 (hh f).2.2
    let E (f : V) := (z f,cubicQ f.val)
    have hi : Function.Injective E := by
      intro f g hfg
      exact Subtype.ext (cubic_invariants_inj (hh f).1.1 (hh g).1.1 (hh f).1.2.1
        (hh g).1.2.1 ((hv f).1.trans (hv g).1.symm) ((hv f).2.trans (hv g).2.symm)
        (congrArg Prod.snd hfg))
    have hx : ((-4*p.2^3:ℤ):ℝ) ≤ 4*141912^3*T^6 := by
      have hh' := pow_le_pow_left₀ (abs_nonneg _) (mem_intInterval.mp (mem_product.mp hp).2) 3
      push_cast
      calc
        _ ≤ 4*|(p.2:ℝ)^3| := by linarith [neg_le_abs ((p.2:ℝ)^3)]
        _ ≤ _ := by rw [abs_pow];linarith
    have h' := h (by linarith) hx (univ.image E) (by
      intro u hu
      obtain ⟨f,_,rfl⟩ := mem_image.mp hu
      exact (hz f).trans (by rw [(hv f).2]))
    rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at h'
  have hsum := Finset.sum_fiberwise_of_maps_to (s := s) (t := cubicCodeBox T)
    (g := F) hu (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [← hsum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,cubicCodeBox,card_product,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 216*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ 141912*T^2 by nlinarith)).2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity)).trans_eq (by ring)

end
end Matrices
