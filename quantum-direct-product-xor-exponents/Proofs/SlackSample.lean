module

public import Proofs.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Estimating unused delay in units of one complete sample and its inverse.
The mean-square error is linear in that unused delay. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock
open scoped Classical
variable {X A I : Type} [Fintype I] {D z c m r : ℝ} {k L : ℕ}

def Accurate (p v : Vec I) (K m : ℝ) :=
  |∑ i,p i*(v i-m)| ≤ K ∧ (∑ i,p i*(v i-m)^2) ≤ K*(1+m)

def precision (D : ℝ) := 1+7*D*B 2 + 7*(D*B 2)^2 + 14*D*(B 1)^2

theorem precision_ge (hD : 0 < D) : 1 ≤ precision D := by
  have := B_pos 2
  unfold precision
  linarith [show 0 ≤ 7*D*B 2 by positivity,sq_nonneg (D*B 2),show 0 ≤ 14*D*(B 1)^2 by positivity]

theorem rescale (hD : 0 < D) (hL : 2 ≤ L) (hz : 0 ≤ z) (hz' : z ≤ D*L^2)
    (hm : 0 ≤ m) (he : z*(1-c)=m) {p g : Vec I}
    (h₁ : |∑ i,p i*(g i-c)| ≤ 7*firstErr L) (h₂ : (∑ i,p i*(g i-c)^2) ≤ 7*secondErr L c) :
    Accurate p (fun i => z*(1-g i)) (precision D) m := by
  have h₃ : z*(L:ℝ)⁻¹^2 ≤ D := by
    rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)];exact hz'
  have he' (i) : z*(1-g i)-m = -z*(g i-c) := by linarith
  have hb := B_pos 2
  constructor
  · have hs : ∑ i,p i*(z*(1-g i)-m) = -z*∑ i,p i*(g i-c) := by
      simp only [he',mul_sum,mul_left_comm (-z)]
    rw [hs,abs_mul,abs_neg,abs_of_nonneg hz]
    refine (mul_le_mul_of_nonneg_left h₁ hz).trans ?_
    unfold firstErr precision
    linarith only [mul_le_mul_of_nonneg_right h₃ hb.le,sq_nonneg (D*B 2),
      show 0 ≤ 14*D*(B 1)^2 by positivity]
  have hs : ∑ i,p i*(z*(1-g i)-m)^2 = z^2*∑ i,p i*(g i-c)^2 := by
    simp only [he',mul_sum,mul_pow,neg_sq,mul_left_comm (z^2)]
  rw [hs]
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
  have h₄ : z^2*(firstErr L)^2 ≤ (D*B 2)^2 := by
    rw [←mul_pow]
    refine pow_le_pow_left₀ (by unfold firstErr;positivity) ?_ _
    unfold firstErr;rw [mul_comm (B 2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ hb.le
  have h₅ : z^2*(1-c^2)*(B 1*(L:ℝ)⁻¹)^2 ≤ 2*D*(B 1)^2*m := by
    have hu : z*(1-c^2) ≤ 2*m := by linarith [mul_nonneg hz (sq_nonneg (1-c))]
    have hh := mul_le_mul hu h₃ (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (B 1))]
  have hf : 0 ≤ 7*D*B 2 := by positivity
  have hh : 0 ≤ 14*D*(B 1)^2 := by positivity
  unfold secondErr precision
  linarith only [h₄,h₅,hf,hh,hm,mul_nonneg hf hm,mul_nonneg (sq_nonneg (D*B 2)) hm]

def slack (D r : ℝ) (d : Vec X) (w : Word X k) := (D*k-∑ i,d (w i))/r

theorem slack_range {d : Vec X} (hd : ∀ x,0 ≤ d x) (hb : ∀ x,d x ≤ D)
    (hr : 0 < r) (w : Word X k) : 0 ≤ slack D r d w ∧ slack D r d w ≤ D*k/r := by
  have h := sum_le_sum (s:=univ) (fun i _ => hb (w i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at h
  exact ⟨div_nonneg (sub_nonneg.mpr h) hr.le,
    div_le_div_of_nonneg_right (sub_le_self _ (sum_nonneg fun _ _ => hd _)) hr.le⟩

theorem slack_sample [Fintype X] [Fintype A] {enc : X → Cube A} (hi : Function.Injective enc)
    {d : Vec X} (hD : 0 < D) (hd : ∀ x,0 ≤ d x) (hb : ∀ x,d x ≤ D)
    (hk : 0 < k) (hL : 2 ≤ L) (hl : (k:ℝ) ≤ L^3) (hr : (L:ℝ) ≤ r) :
    ∃ S : Sample enc k ((13*Fintype.card A)*L),∀ w,
      Accurate (S.prob w) S.value (precision D) (slack D r d w) := by
  let g x := 1-2*(D-d x)/D
  have hg (x) : |g x| ≤ 1 := by
    unfold g
    have h₁ : 0 ≤ 2*(D-d x)/D := div_nonneg (by linarith [hb x]) hD.le
    have h₂ : 2*(D-d x)/D ≤ 2 := (div_le_iff₀ hD).mpr (by linarith [hd x])
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let z := D*k/(2*r)
  have hp : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hz : z ≤ D*L^2 := by
    rw [show z = D*k/(2*r) from rfl,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hD.le,
      mul_le_mul_of_nonneg_left hr (show 0 ≤ D*L^2 by positivity),
      show 0 ≤ D*L^3 by positivity]
  obtain ⟨S,hs⟩ := sample hi g hg hk hL
  refine ⟨{S with value := fun i => z*(1-S.value i)},fun w => ?_⟩
  have he : z*(1-average g w)=slack D r d w := by
    unfold z average g slack
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      div_eq_mul_inv,←sum_mul,←mul_sum]
    field_simp;ring
  exact rescale hD hL (by unfold z;positivity) hz (slack_range hd hb hp w).1 he (hs w).1 (hs w).2

end DirectProduct.Counting
