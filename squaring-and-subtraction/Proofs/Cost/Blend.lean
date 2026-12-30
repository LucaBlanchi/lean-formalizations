module

public import Proofs.Cost.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convex comparison of one chain with a projected chain and several longer tests. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

def Blend (S : Finset ℕ) (x y : ℝ) (X : ℕ → ℝ) :=
  2 * S.card * x ≤ S.card * y + ∑ i ∈ S, X i

variable {S : Finset ℕ} {x y t x' y' t' z z' : ℝ} {X Y T Z : ℕ → ℝ}

lemma Blend.add (a : Blend S x x' X) (b : Blend S y y' Y) :
    Blend S (x+y) (x'+y') (fun i => X i + Y i) := by
  unfold Blend at *
  rw [sum_add_distrib]
  linarith

lemma Blend.mul (a : Blend S x x' X) {p : ℝ} (hp : 0 ≤ p) :
    Blend S (p*x) (p*x') (fun i => p * X i) := by
  unfold Blend at *
  rw [← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left a hp]

lemma Blend.div (a : Blend S x x' X) (k : ℕ) :
    Blend S (x/2^k) (x'/2^k) (fun i => X i / 2^k) := by
  simpa only [div_eq_inv_mul] using a.mul (show (0:ℝ) ≤ ((2:ℝ)^k)⁻¹ by positivity)

lemma Blend.gate {op : Bool} (a : Blend S x x' X) (b : Blend S y y' Y) (c : Blend S t t' T)
    (u : Gate op x y t z) (v : Gate op x' y' t' z') (w : ∀ i ∈ S, Gate op (X i) (Y i) (T i) (Z i)) :
    Blend S z z' Z := by
  cases op
  · obtain ⟨_,p,q,e,h,eq⟩ := u
    have d := ((a.mul h.1).add (b.mul h.2.1)).add (c.mul h.2.2.1)
    rw [eq] at d
    exact le_trans d (add_le_add (mul_le_mul_of_nonneg_left (v.1 p q e h) (by positivity))
      (sum_le_sum fun i hi => (w i hi).1 p q e h))
  change z = x+y at u
  change z' = x'+y' at v
  rw [u,v]
  exact le_trans (a.add b) (add_le_add le_rfl (sum_le_sum fun i hi =>
    (show Z i = X i + Y i from w i hi).ge))

lemma blend_constant (x : ℝ) : Blend S x x (fun _ => x) := by
  unfold Blend
  simp only [sum_const,nsmul_eq_mul]
  linarith

lemma blend_congr (a : Blend S x y X) (h : ∀ i ∈ S, X i = Y i) : Blend S x y Y := by
  unfold Blend at *
  rwa [← sum_congr rfl h]

lemma blend_dominated (n : ∀ i ∈ S, 0 ≤ X i)
    (b : ∃ i ∈ S, 2 * S.card * x ≤ X i) : Blend S x 0 X := by
  obtain ⟨i,hi,le⟩ := b
  unfold Blend
  rw [mul_zero,zero_add]
  exact le.trans (single_le_sum n hi)

lemma blend_vanish {f : ℕ → ℕ} {k C d : ℕ} (u : x ≤ 1) (n : ∀ i ∈ S, 0 ≤ X i)
    (small : 2*S.card ≤ 2^k)
    (b : ∃ i ∈ S, f i + k + C ≤ d ∧ 1 / 2^C ≤ X i) :
    Blend S (x / 2^d) 0 (fun i => X i / 2^f i) := by
  apply blend_dominated (fun i hi => div_nonneg (n i hi) (by positivity))
  obtain ⟨i,hi,e,l⟩ := b
  refine ⟨i,hi,?_⟩
  rw [← mul_div_assoc]
  have sb : (2:ℝ) * S.card * x ≤ 2^k :=
    (mul_le_of_le_one_right (by positivity) u).trans (by exact_mod_cast small)
  calc
    _ ≤ (2:ℝ)^k / 2^d := div_le_div_of_nonneg_right sb (by positivity)
    _ ≤ (2:ℝ)^k / 2^(f i+k+C) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) e)
    _ = (1/(2:ℝ)^C)/2^f i := by rw [pow_add,pow_add]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right l (by positivity)

end AMC.Cost
