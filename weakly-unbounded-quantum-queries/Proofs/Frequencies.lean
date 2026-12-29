module

public import Proofs.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential tilting counts pairs of sparse frequency tuples. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} {I : Type} [Fintype I]


abbrev Pair (I V : Type) := (I → V) × (I → V)
def size {T : Type} [Zero T] (a : I → T) := #{i | a i ≠ 0}
def used (z : Pair I V) := size z.1 + size z.2
def short (q : ℕ) (I V : Type) [Fintype I] [Fintype V] [Zero V] [DecidableEq I] :=
  {z : Pair I V | size z.1 + size z.2 ≤ q}.toFinset

omit [Fintype V] [AddCommGroup V] in
theorem grow {T : Type} [AddZeroClass T] [DecidableEq I] (a : I → T) (i : I) (v : T) :
    size (Pi.single i v+a) ≤ size a + 1 := by
  apply le_trans _ (card_insert_le i _)
  apply card_le_card
  intro j hj
  by_cases h : j=i
  · exact mem_insert.mpr (.inl h)
  exact mem_insert.mpr (.inr (by simpa only [mem_filter,Pi.add_apply,Pi.single_eq_of_ne h,
    zero_add] using hj))

def boost (v : V) : ℝ := 1 + if v = 0 then 3 else 0

omit [Fintype V] in
theorem boost_product (a : I → V) :
    (∏ i, boost (a i)) * 4^(size a) = (4:ℝ)^(Fintype.card I) := by
  have he : (4:ℝ)^(size a) = ∏ i, if a i ≠ 0 then (4:ℝ) else 1 := by
    rw [← prod_filter,prod_const];rfl
  rw [he,← prod_mul_distrib]
  have hw (i : I) : boost (a i) * (if a i ≠ 0 then (4:ℝ) else 1) = 4 := by
    by_cases h : a i=0 <;> norm_num [boost,h]
  simp only [hw,prod_const,card_univ]

theorem boost_sum [DecidableEq I] :
    (∑ a : I → V, ∏ i, boost (a i)) = ((Fintype.card V:ℝ)+3)^Fintype.card I := by
  rw [← Fintype.prod_sum (κ:=fun _ : I => V) (fun _ v => boost v)]
  simp [boost,sum_add_distrib]

theorem bernoulli {n : ℕ} (x : ℝ) (hx : 6*n ≤ x) (h : 0 < x) :
    (x+3)^n ≤ 2*x^n := by
  have hw : x ≤ x+3 := by linarith
  have hl := one_add_mul_le_pow (a:=(x/(x+3)-1)) (by linarith [div_pos h (by linarith : 0<x+3)]) n
  rw [add_sub_cancel,div_pow,le_div_iff₀ (by positivity)] at hl
  have hb : (1:ℝ)/2 ≤ 1 + n*(x/(x+3)-1) := by
    field_simp
    linarith
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (x+3)^n by positivity),hl]

theorem short_bound [DecidableEq I] (h : 6*Fintype.card I ≤ Fintype.card V) :
    Real.sqrt (#(short q I V)) * (2:ℝ)^(2*Fintype.card I) ≤ 2^q*(2*Fintype.card (I → V)) := by
  let f (z : Pair I V) := (∏ i, boost (z.1 i)) * (∏ i, boost (z.2 i))
  have hs : ∑ z, f z = (((Fintype.card V:ℝ)+3)^Fintype.card I)^2 := by
    simp only [f,Fintype.sum_prod_type,←mul_sum,←sum_mul,boost_sum,pow_two]
  have ht : ∑ z ∈ short q I V, (4:ℝ)^(2*Fintype.card I) ≤ ∑ z, f z * 4^q := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => by unfold f boost; apply mul_nonneg _ (by positivity); apply mul_nonneg <;>
        apply prod_nonneg <;> intro i _ <;> split <;> norm_num))
    intro z hz
    have hu : size z.1 + size z.2 ≤ q := by simpa [short] using hz
    have hp : 0 ≤ f z := by
      unfold f boost
      apply mul_nonneg <;> apply prod_nonneg <;> intro i _ <;> split <;> norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hu) hp)
    rw [pow_add,two_mul,pow_add]
    unfold f
    rw [mul_mul_mul_comm,boost_product,boost_product]
  rw [sum_const,nsmul_eq_mul,←sum_mul,hs] at ht
  have hb := bernoulli (Fintype.card V) (by exact_mod_cast h) (by positivity)
  have he := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hb 2) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,←pow_mul,←pow_mul,Fintype.card_fun,Nat.cast_pow,
    Nat.mul_comm q 2,pow_mul (2:ℝ) 2 q,Nat.mul_comm (2*Fintype.card I) 2,pow_mul,show (2:ℝ)^2=4 by norm_num,mul_comm (4^q)]
  exact he

end WeakQueries.Window
