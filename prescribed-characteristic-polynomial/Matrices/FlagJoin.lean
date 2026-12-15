module

public import Matrices.FlagChain

@[expose] public section


namespace Matrices
open Module
noncomputable section

variable {n r : ℕ}

def joinFlag (p : Σ _ : RatSpace n, Fin r → RatSpace n) :
    Fin (r+1) → RatSpace n := Fin.cons p.1 p.2

theorem joinFlag_injective : Function.Injective (joinFlag (n:=n) (r:=r)) := by
  rintro ⟨U,F⟩ ⟨V,G⟩ h
  have he : U = V ∧ F = G := Fin.cons_inj.mp h
  rw [he.1, he.2]

open scoped Classical in
def joinFlags (S : Finset (RatSpace n)) (T : RatSpace n → Finset (Fin r → RatSpace n)) :=
  (S.sigma T).image joinFlag

theorem joinFlags_sum (S : Finset (RatSpace n)) (T : RatSpace n → Finset (Fin r → RatSpace n))
    (m : Fin (r+2) → ℕ) :
    (∑ F ∈ joinFlags S T, 1 / chainHeight m F) =
      ∑ U ∈ S, ∑ F ∈ T U, 1 / chainHeight m (Fin.cons U F) := by
  rw [joinFlags, Finset.sum_image joinFlag_injective.injOn, Finset.sum_sigma]
  rfl

theorem joinFlags_mass (S : Finset (RatSpace n)) (T : RatSpace n → Finset (Fin r → RatSpace n))
    (m : Fin (r+2) → ℕ) {B C x : ℝ} (hb : 0 ≤ B) (hx : 0 ≤ x)
    (hs : x ≤ B * ∑ U ∈ S, 1 / rationalHeight U ^ (m 0 + chainTailSum m))
    (ht : ∀ U ∈ S, x^r ≤ C * rationalHeight U ^ chainTailSum (chainTail m) *
      ∑ F ∈ T U, 1 / chainHeight (chainTail m) F) :
    x^(r+1) ≤ B * C * ∑ F ∈ joinFlags S T, 1 / chainHeight m F := by
  rw [pow_succ', joinFlags_sum, mul_assoc B]
  refine (mul_le_mul_of_nonneg_right hs (pow_nonneg hx _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  refine (mul_le_mul_of_nonneg_left (ht U hU)
    (one_div_nonneg.mpr (pow_nonneg (rationalHeight_pos _).le _))).trans_eq ?_
  rw [chainTailSum_eq, ← add_assoc, pow_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  rw [chainHeight_cons]
  have hu := rationalHeight_pos U
  have hf := chainHeight_pos (chainTail m) F
  field_simp

end
end Matrices
