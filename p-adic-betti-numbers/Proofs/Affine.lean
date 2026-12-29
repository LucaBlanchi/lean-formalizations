module

public import Proofs.Independence

@[expose] public noncomputable section

namespace PadicBetti

open Classical MvPolynomial

variable {ι : Type} {p : ℕ} [Fact p.Prime] {x : ι → ℚ_[p]}

theorem independent_change (hx : AlgebraicIndependent ℚ x)
    (f g : ι → MvPolynomial ι ℚ) (h : ∀ i, bind₁ g (f i) = X i) :
    AlgebraicIndependent ℚ (fun i => aeval x (f i)) := by
  rw [algebraicIndependent_iff] at hx ⊢
  intro P he
  rw [← aeval_bind₁] at he
  have e := congrArg (bind₁ g) (hx _ he)
  rw [bind₁_bind₁, funext h, bind₁_X_left, map_zero] at e
  exact e

theorem independent_translate (hx : AlgebraicIndependent ℚ x) (z : ℤ) :
    AlgebraicIndependent ℚ (fun i => (z : ℚ_[p]) + x i) := by
  have h := independent_change hx
    (fun i => (z : MvPolynomial ι ℚ) + X i)
    (fun i => X i - (z : MvPolynomial ι ℚ)) (by intro i; simp)
  simpa using h

theorem independent_shift [DecidableEq ι] (hx : AlgebraicIndependent ℚ x) (z : ℤ) (o : ι) :
    AlgebraicIndependent ℚ (fun i => (z : ℚ_[p]) - x o + if i = o then 0 else x i) := by
  have h := independent_change hx
    (fun i => (z : MvPolynomial ι ℚ) - X o + if i = o then 0 else X i)
    (fun i => if i = o then (z : MvPolynomial ι ℚ) - X o else X i - X o)
    (by
      intro i
      by_cases hi : i = o
      · subst i; simp
      · simp [hi])
  have e : (fun i => aeval x ((z : MvPolynomial ι ℚ) - X o + if i = o then 0 else X i)) =
      (fun i => (z : ℚ_[p]) - x o + if i = o then 0 else x i) := by
    funext i
    by_cases hi : i = o <;> simp [hi]
  rw [e] at h
  exact h

end PadicBetti
