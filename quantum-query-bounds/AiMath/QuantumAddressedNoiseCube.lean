module

public import AiMath.QuantumAddressedNoiseTensor
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

 theorem noiseMean_cube_split {n : ℕ} (f : Cube (n+1) → ℝ) :
    noiseMean f = (noiseMean (fun x => f (Fin.cons false x))+
      noiseMean (fun x => f (Fin.cons true x)))/2 := by
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  change (∑ y, f (Fin.cons true y))+(∑ y,f (Fin.cons false y))=∑ x,f x at he
  unfold noiseMean
  simp only [Cube,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [← he,pow_succ]
  field_simp
  ring

/-- Independent symmetric noise on every coordinate of the Boolean cube. -/
noncomputable def cubeNoise : (n : ℕ) → ℝ → (Cube n → ℝ) → Cube n → ℝ
  | 0,_,f,x => f x
  | n+1,s,f,x =>
    let g0 := cubeNoise n s (fun y => f (Fin.cons false y)) (Fin.tail x)
    let g1 := cubeNoise n s (fun y => f (Fin.cons true y)) (Fin.tail x)
    if x 0 then (1-s)/2*g0+(1+s)/2*g1 else (1+s)/2*g0+(1-s)/2*g1

 theorem cubeNoise_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ cubeNoise n s f x := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    have h0 := ih (fun y => f (Fin.cons false y)) (fun y => hf _) (Fin.tail x)
    have h1 := ih (fun y => f (Fin.cons true y)) (fun y => hf _) (Fin.tail x)
    simp only [cubeNoise]
    split <;> apply add_nonneg <;> apply mul_nonneg <;> first | assumption | linarith

/-- Bonami–Beckner's L^(1+s²)-to-L² estimate for nonnegative cube functions,
expressed in power form with normalized counting measure. -/
theorem cubeNoise_hypercontractive {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (noiseMean (fun x => (cubeNoise n s f x)^2))^((1+s^2)/2) ≤
      noiseMean (fun x => (f x)^(1+s^2)) := by
  let r := 1+s^2
  have hr : 1 ≤ r := by dsimp [r]; nlinarith [sq_nonneg s]
  have hr2 : r ≤ 2 := by dsimp [r]; nlinarith
  induction n with
  | zero =>
    have he (x : Cube 0) : (f x ^ 2)^((1+s^2)/2)= (f x)^(1+s^2) := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (hf _)]
      congr 1
      ring
    simp [noiseMean,cubeNoise,he]
  | succ n ih =>
    let g0 := cubeNoise n s (fun y => f (Fin.cons false y))
    let g1 := cubeNoise n s (fun y => f (Fin.cons true y))
    have h0 : ∀ y, 0 ≤ g0 y := cubeNoise_nonneg hs hs1 _ (fun y => hf _)
    have h1 : ∀ y, 0 ≤ g1 y := cubeNoise_nonneg hs hs1 _ (fun y => hf _)
    have hm : noiseMean (fun x => (cubeNoise (n+1) s f x)^2) =
        noiseMean (fun y => (((1+s)/2*g0 y+(1-s)/2*g1 y)^2+
          ((1-s)/2*g0 y+(1+s)/2*g1 y)^2)/2) := by
      rw [noiseMean_cube_split]
      simp only [cubeNoise,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false,ite_true]
      rw [show (fun y : Cube n => (((1+s)/2*g0 y+(1-s)/2*g1 y)^2+
        ((1-s)/2*g0 y+(1+s)/2*g1 y)^2)/2) =
        (fun y => (1/2)*(((1+s)/2*g0 y+(1-s)/2*g1 y)^2+
          ((1-s)/2*g0 y+(1+s)/2*g1 y)^2)) by funext y; ring,
        noiseMean_mul,noiseMean_add]
      dsimp [g0,g1]
      ring
    rw [hm]
    have he := noiseMean_mono (fun y => noise_two_point_channel hs hs1 (h0 y) (h1 y))
    have hp := Real.rpow_le_rpow (noiseMean_nonneg (fun y => by positivity)) he
      (show 0 ≤ (1+s^2)/2 by positivity)
    apply hp.trans
    apply (noise_mixed_norm hr hr2 g0 g1 h0 h1).trans
    rw [noiseMean_cube_split]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih _ (fun y => hf _)) (ih _ (fun y => hf _))) (by norm_num)

#print axioms cubeNoise_hypercontractive
end AiMath.Quantum
