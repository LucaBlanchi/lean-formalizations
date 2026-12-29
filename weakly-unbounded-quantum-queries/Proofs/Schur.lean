module

public import Proofs.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weighted Schur bound for toggling one coordinate per block.
We only need the separate bound q on each block weight. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

abbrev Mask (I V : Type) := I → Cube V

variable {V I : Type} [Fintype I] [Fintype V] [Nonempty V] {q : ℕ}

def thin (q : ℕ) (s : Mask I V) := ∀ i, #{j | s i j ≠ 0} ≤ q

def toggle (z : I → V) : Mask I V := fun i => Pi.single (z i) 1

def tilt (V : Type) [Fintype V] (b : Bit) : ℝ :=
  if b = 0 then 1/Real.sqrt (Fintype.card V) else Real.sqrt (Fintype.card V)

def weight (s : Mask I V) (z : I → V) : ℝ := ∏ i, tilt V (s i (z i))

def schur (I V : Type) [Fintype I] [Fintype V] (q : ℕ) : ℝ :=
  (Real.sqrt (Fintype.card V)*(1+(q:ℝ)))^(Fintype.card I)

theorem weight_pos (s : Mask I V) (z : I → V) : 0 < weight s z := by
  refine prod_pos fun i _ => ?_
  unfold tilt
  split <;> positivity

theorem flip_weight (s : Mask I V) (z : I → V) :
    weight s z * weight (toggle z+s) z = 1 := by
  rw [weight,weight,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  simp only [Pi.add_apply,toggle,Pi.single_eq_same]
  have h : Real.sqrt (Fintype.card V) ≠ 0 := by positivity
  rcases bit_cases (s i (z i)) with he|he <;>
    simp [tilt,he,show (1:Bit)+1=0 by decide,h]

theorem tilt_sum (s : Cube V) (h : #{i | s i ≠ 0} ≤ q) :
    ∑ i, tilt V (s i) ≤ Real.sqrt (Fintype.card V)*(1+(q:ℝ)) := by
  let t := Real.sqrt (Fintype.card V)
  have ht : 0 < t := by unfold t;positivity
  calc
    _ ≤ ∑ i, (1/t + (if s i ≠ 0 then 1 else 0)*t) := by
      refine sum_le_sum fun i _ => ?_
      by_cases e : s i = 0
      · simp [tilt,e,t]
      simp only [tilt,ite_eq_right e,ite_eq_left e,one_mul]
      exact le_add_of_nonneg_left (by positivity)
    _ = t + (#{i | s i ≠ 0}:ℝ)*t := by
      rw [sum_add_distrib,← sum_mul,sum_boole,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,
        mul_one,add_left_inj,div_eq_iff ht.ne']
      exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    _ ≤ _ := by
      rw [mul_add,mul_one,mul_comm _ (q:ℝ)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht.le) _

theorem row_sum [DecidableEq I] {s : Mask I V} (h : thin q s) : ∑ z, weight s z ≤ schur I V q := by
  unfold weight schur
  rw [← Fintype.prod_sum (κ:=fun _ : I => V) (fun i j => tilt V (s i j))]
  simpa only [prod_const,card_univ] using prod_le_prod₀ (f:=fun i => ∑ j, tilt V (s i j))
    (s:=(univ : Finset I)) (fun i _ => sum_nonneg fun j _ => by unfold tilt;split <;> positivity)
    (fun i _ => tilt_sum (s i) (h i))

omit [Fintype V] [Fintype I] [Nonempty V] in
theorem twice_toggle (s : Mask I V) (z : I → V) : toggle z + (toggle z + s) = s := by
  ext i j
  simp only [Pi.add_apply,← add_assoc,bit_double,zero_add]

theorem square_bound (s : Mask I V) (z : I → V) (a b : ℝ) :
    2*(a*b) ≤ weight s z*a^2 + weight (toggle z+s) z*b^2 := by
  apply le_of_mul_le_mul_left _ (weight_pos s z)
  rw [mul_add,← mul_assoc (weight s z) (weight (toggle z+s) z),flip_weight]
  nlinarith only [sq_nonneg (weight s z*a-b)]

theorem square_total [DecidableEq I] {u : Mask I V → ℝ} (hu : ∑ s, u s^2=1)
    (hs : ∀ s, u s ≠ 0 → thin q s) :
    ∑ z, ∑ s, weight s z*u s^2 ≤ schur I V q := by
  rw [sum_comm]
  calc
    _ ≤ ∑ s, schur I V q * u s^2 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : u i = 0
      · simp [hi]
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row_sum (hs i hi)) (sq_nonneg _)
    _ = _ := by rw [← mul_sum,hu,mul_one]

theorem toggle_sum [DecidableEq I] {u v : Mask I V → ℝ} (hu : ∑ s, u s^2=1) (hv : ∑ s, v s^2=1)
    (hs : ∀ s, u s ≠ 0 → thin q s) (ht : ∀ s, v s ≠ 0 → thin q s) :
    ∑ z, ∑ s, u s*v (toggle z+s) ≤ schur I V q := by
  have eq (z : I → V) :
      ∑ s, weight (toggle z+s) z*v (toggle z+s)^2 = ∑ s, weight s z*v s^2 :=
    Equiv.sum_comp (Equiv.addLeft (toggle z)) (fun s => weight s z*v s^2)
  have hh : 2*(∑ z, ∑ s, u s*v (toggle z+s)) ≤
      ∑ z, ∑ s, (weight s z*u s^2 + weight (toggle z+s) z*v (toggle z+s)^2) := by
    simp only [mul_sum]
    exact sum_le_sum fun z _ => sum_le_sum fun s _ => square_bound _ _ _ _
  simp only [sum_add_distrib,eq] at hh
  linarith only [hh,square_total hu hs,square_total hv ht]

end WeakQueries
