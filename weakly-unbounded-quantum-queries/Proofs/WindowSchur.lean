module

public import Proofs.Frequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Schur weights with a separate dyadic cost for each occupied coordinate. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


def mass {r : ℕ} (a : Mask (Fin r) V) := ∑ i, size (a i)

def charge (a : Mask (Fin r) V) (z : Fin r → V) (u : ℝ) :=
  weight a z * u^2 / 2^mass a

theorem row (a : Mask (Fin r) V) :
    ∑ z, weight a z ≤ Real.sqrt (Fintype.card V)^r * 2^mass a := by
  unfold weight mass
  rw [← Fintype.prod_sum (κ:=fun _ : Fin r => V) (fun i j => tilt V (a i j)), ←prod_pow_eq_pow_sum]
  have e : Real.sqrt (Fintype.card V)^r =
      ∏ _i : Fin r, Real.sqrt (Fintype.card V) := by simp
  rw [e,←prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => by unfold tilt;split <;> positivity)
    (fun i _ => ?_)
  refine (tilt_sum (a i) (q:=size (a i)) (by unfold size;apply card_le_card;intro j hj;simpa using hj)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ht : size (a i)+1 ≤ 2^size (a i) := Nat.lt_two_pow_self
  rw [add_comm]
  exact_mod_cast ht

theorem total_charge (u : Mask (Fin r) V → ℝ) (hu : ∑ i, u i^2=1) :
    ∑ z, ∑ i, charge i z (u i) ≤ Real.sqrt (Fintype.card V)^r := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i, Real.sqrt (Fintype.card V)^r * u i^2 := by
      refine sum_le_sum fun i _ => ?_
      unfold charge
      rw [←sum_div,←sum_mul,div_le_iff₀ (by positivity),mul_right_comm _ (u i^2)]
      exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
    _ = _ := by rw [← mul_sum,hu,mul_one]

omit [AddCommGroup V] in
theorem update (u : Mask (Fin r) V) (i : Fin r) (v : V) :
    mass (Pi.single i (Pi.single v 1)+u) ≤ mass u+1 := by
  let f := fun j => if j=i then 1 else (0:ℕ)
  have he : ∑ j, f j = 1 := by simp [f]
  rw [← he,mass,mass,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j=i
  · subst j
    simp only [f,ite_true,Pi.add_apply,Pi.single_eq_same]
    exact grow (u i) v _
  simp [f,hj,Pi.single_eq_of_ne]

end WeakQueries.Window
