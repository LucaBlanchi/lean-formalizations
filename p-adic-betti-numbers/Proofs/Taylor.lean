module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace PadicBetti

open Classical MvPolynomial

variable {ι : Type}

/-- First-order Taylor identity over the integers with an integral remainder. -/
theorem one_jump (P : MvPolynomial ι ℤ) (i : ι) (x y : ι → ℤ) (δ : ℤ)
    (h : ∀ j, y j = x j + if j = i then δ else 0) :
    ∃ r : ℤ, eval y P = eval x P + δ * eval x (pderiv i P) + δ^2 * r := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add P Q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r+s, ?_⟩
    simp only [map_add,hr,hs]
    ring
  | mul_X P j hp =>
    obtain ⟨r,hr⟩ := hp
    by_cases hj : j = i
    · subst j
      refine ⟨r * (x i + δ) + eval x (pderiv i P), ?_⟩
      simp only [map_mul, eval_X, hr, h, ite_true, pderiv_mul, pderiv_X_self, mul_one, map_add]
      ring
    · refine ⟨r * x j, ?_⟩
      simp only [map_mul, eval_X, hr, h, hj, ite_false, add_zero, pderiv_mul,
        pderiv_X_of_ne hj, mul_zero]
      ring

theorem jump_divides {P : MvPolynomial ι ℤ} {i : ι} {x y : ι → ℤ} {δ : ℤ}
    (h : ∀ j, y j = x j + if j = i then δ else 0) (hd : δ ≠ 0)
    (hx : eval x P = 0) (hy : eval y P = 0) :
    δ ∣ eval x (pderiv i P) := by
  obtain ⟨r,hr⟩ := one_jump P i x y δ h
  rw [hx,hy,zero_add,sq,mul_assoc,← mul_add] at hr
  have he := (mul_eq_zero.mp hr.symm).resolve_left hd
  exact ⟨-r, by rw [mul_neg,eq_neg_iff_add_eq_zero]; exact he⟩

theorem derivative_smaller (P : MvPolynomial ι ℤ) (i : ι) (h : 0 < P.totalDegree) :
    (pderiv i P).totalDegree < P.totalDegree := by
  refine (Finset.sup_lt_iff h).mpr ?_
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h' := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h'
  exact h'

theorem constant_of_no_derivatives (P : MvPolynomial ι ℤ)
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_C]
  by_cases hm : m = 0
  · simp [hm]
  rw [ite_eq_right (Ne.symm hm)]
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hm
  have he := congrArg (fun Q : MvPolynomial ι ℤ => Q.coeff (m-Finsupp.single i 1)) (h i)
  simp only [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi] at he
  exact (mul_eq_zero.mp he).resolve_right (by omega)

end PadicBetti
