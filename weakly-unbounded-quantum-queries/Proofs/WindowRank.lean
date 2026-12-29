module

public import Proofs.WindowFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-sided rank estimate using orthogonal input coordinates. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} {I W : Type} [Fintype I] [Fintype W] (L : Form V)


def modulate (z : W → Pair I V) (u : W → ℝ) (x : Pair I V) := fun j => chi L (z j) x * u j

variable [DecidableEq I]
theorem weighted (G : Gate W) (u : W → ℝ) (z : W → Pair I V) (t : Pair I V)
    {σ : (I → V) → I → V} (h : Function.Injective σ) :
    inner (∑ x, (tri L σ x * chi L t x) • G.act (modulate L z u x))
      (∑ x, (tri L σ x * chi L t x) • G.act (modulate L z u x)) ≤
      (Fintype.card (I → V):ℝ)^2*inner u u := by
  let c (x) := tri L σ x * chi L t x
  have eq : ∑ x, c x • G.act (modulate L z u x) =
      G.act (∑ x, c x • modulate L z u x) := by
    rw [map_sum];simp only [map_smul]
  rw [eq, G.preserve]
  unfold inner
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e : (∑ x, c x • modulate L z u x) i = (∑ x, tri L σ x * chi L (t+z i) x) * u i := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,modulate,sum_mul,chi_add,mul_assoc]
  rw [e,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq];simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (tri_flat L h (t+z i)) 2)
    (mul_self_nonneg _)

theorem sparse_correlation (G H : Gate W) (u v : W → ℝ) (z y : W → Pair I V)
    (hu : ∀ i, u i ≠ 0 → z i ∈ short q I V)
    {σ : (I → V) → I → V} (h : Function.Injective σ) :
    ∑ x, tri L σ x * inner (G.act (modulate L z u x)) (H.act (modulate L y v x)) ≤
    (Real.sqrt (#(short q I V)) * Real.sqrt (inner u u)) *
      ((Fintype.card (I → V):ℝ)*Real.sqrt (inner v v)) := by
  let S := short q I V
  have expand (x) : G.act (modulate L z u x) = ∑ t ∈ S, chi L t x • G.act (slice z u t) := by
    change G.act (fun i => chi L (z i) x * u i) = _
    rw [← slice_sum z u (fun i => chi L i x),map_sum]
    simp only [map_smul]
    apply (sum_subset (subset_univ S) ?_).symm
    intro t _ ht
    have e : slice z u t = 0 := by
      ext i
      by_cases h : z i=t
      · simp [slice,h,show u i=0 by by_contra he; exact ht (h ▸ hu i he)]
      simp [slice,h]
    simp [e]
  let a t := Real.sqrt (inner (slice z u t) (slice z u t))
  have hs : ∑ t ∈ S, a t ≤ Real.sqrt (#S) * Real.sqrt (inner u u) := by
    have ha := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) a
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at ha
    refine ha.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    simp only [a,Real.sq_sqrt (inner_pos _)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => inner_pos _)).trans
      (slice_norm z u).le
  have aux (x) : inner (G.act (modulate L z u x)) (H.act (modulate L y v x)) =
      ∑ t ∈ S, chi L t x * inner (G.act (slice z u t)) (H.act (modulate L y v x)) := by
    rw [expand]
    unfold inner
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [aux,mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  let U := G.act (slice z u t)
  let Y := ∑ x, (tri L σ x * chi L t x) • H.act (modulate L y v x)
  have he : ∑ x, tri L σ x * (chi L t x * inner U (H.act (modulate L y v x))) =
      inner Y U := by
    unfold Y
    rw [inner_sum]
    exact sum_congr rfl fun _ _ => by rw [inner_comm,mul_assoc]
  rw [he,mul_comm (a _)]
  refine (le_abs_self _).trans ((inner_cs _ _).trans ?_)
  unfold U a
  rw [G.preserve]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have ht := Real.sqrt_le_sqrt (weighted L H v y t h)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at ht
  exact ht

end WeakQueries.Window
