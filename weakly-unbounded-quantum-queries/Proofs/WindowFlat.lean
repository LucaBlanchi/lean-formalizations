module

public import Proofs.Frequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Flat Walsh spectra and orthogonality on pairs. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} {I W : Type} [Fintype I] [Fintype W] (L : Form V)


def chi (z x : Pair I V) := sign ((L.array I).dot z.1 x.1) * sign ((L.array I).dot z.2 x.2)
def tri (σ : (I → V) → I → V) (x : Pair I V) := sign ((L.array I).dot (σ x.1) x.2)

omit [Fintype V] in
theorem chi_add (z y x : Pair I V) : chi L (z+y) x = chi L z x * chi L y x := by
  simp only [chi,Prod.fst_add,Prod.snd_add,Form.add,sign_add,mul_mul_mul_comm]

omit [Fintype V] in
@[simp] theorem chi_zero (x : Pair I V) : chi L 0 x = 1 := by simp [chi]
omit [Fintype V] in
@[simp] theorem tri_abs (σ : (I → V) → I → V) (x : Pair I V) :
    |tri L σ x| = 1 := abs_sign _

variable [DecidableEq I]
theorem tri_flat {σ : (I → V) → I → V} (h : Function.Injective σ) (z : Pair I V) :
    |∑ x, tri L σ x * chi L z x| ≤ Fintype.card (I → V) := by
  unfold tri chi
  rw [Fintype.sum_prod_type]
  have e (a : I → V) : (∑ b, sign ((L.array I).dot (σ a) b) *
        (sign ((L.array I).dot z.1 a)*sign ((L.array I).dot z.2 b))) =
      sign ((L.array I).dot z.1 a)*
        (if σ a = z.2 then (Fintype.card (I → V):ℝ) else 0) := by
    have hu := (L.array I).ortho (σ a) z.2
    have hv := congrArg (sign ((L.array I).dot z.1 a) * ·) hu
    rw [mul_sum] at hv
    refine Eq.trans (sum_congr rfl fun _ _ => mul_left_comm _ _ _) ?_
    refine hv.trans ?_
    by_cases he : σ a=z.2 <;> simp [he]
  simp only [e]
  obtain ⟨i,hi⟩ := h.bijective_of_finite.2 z.2
  rw [← hi]
  simp [h.eq_iff,abs_mul]

theorem chi_orth (z y : Pair I V) :
    ∑ x, chi L z x * chi L y x = if z=y then (Fintype.card (Pair I V):ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  have e (a b : I → V) : chi L z (a,b) * chi L y (a,b) =
      sign ((L.array I).dot z.1 a)*sign ((L.array I).dot y.1 a)*
      (sign ((L.array I).dot z.2 b)*sign ((L.array I).dot y.2 b)) := mul_mul_mul_comm _ _ _ _
  simp only [e,←mul_sum,←sum_mul,Form.ortho,Fintype.card_prod,Nat.cast_mul]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

def proj (σ : (I → V) → I → V) (q : ℕ) (x : Pair I V) :=
  ∑ z ∈ short q I V, (∑ y, tri L σ y * chi L z y) * chi L z x

theorem proj_sq {σ : (I → V) → I → V} (h : Function.Injective σ) :
    ∑ x, (proj L σ q x)^2 ≤ (#(short q I V):ℝ) * (Fintype.card (Pair I V):ℝ)^2 := by
  let c (z : Pair I V) := ∑ x, tri L σ x * chi L z x
  have eq (z : Pair I V) (hz : z ∈ short q I V) :
      ∑ x, c z * chi L z x * proj L σ q x = c z * c z * Fintype.card (Pair I V) := by
    unfold proj
    simp only [mul_sum]
    rw [sum_comm]
    unfold c
    simp only [mul_mul_mul_comm (∑ x, _) (chi _ _ _) (∑ x, _), ←mul_sum,chi_orth,mul_ite,mul_zero]
    simp [hz]
  simp only [sq,show ∀ x, proj L σ q x * proj L σ q x =
    ∑ z ∈ short q I V, c z * chi L z x * proj L σ q x from fun x => sum_mul _ _ _]
  rw [sum_comm]
  refine le_trans (sum_le_card_nsmul _ _ ((Fintype.card (Pair I V):ℝ)^2) ?_) ?_
  · intro z hz
    rw [eq z hz]
    have hc : c z * c z ≤ Fintype.card (Pair I V) := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (tri_flat L h z) 2
      rw [sq_abs] at hh
      rw [Fintype.card_prod,Nat.cast_mul,←sq,←sq]
      exact hh
    rw [sq];exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  simp [sq]

theorem proj_eval (σ : (I → V) → I → V) (z : Pair I V) (hz : z ∈ short q I V) :
    ∑ x, proj L σ q x * chi L z x =
    (∑ x, tri L σ x * chi L z x) * Fintype.card (Pair I V) := by
  unfold proj
  let c (y : Pair I V) := ∑ x, tri L σ x * chi L y x
  change (∑ x, (∑ y ∈ short q I V, c y * chi L y x) * chi L z x) = c z * _
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,chi_orth,mul_ite,mul_zero]
  simp [hz]

end WeakQueries.Window
