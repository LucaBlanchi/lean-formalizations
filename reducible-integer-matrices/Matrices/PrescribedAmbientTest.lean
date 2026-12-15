module

public import Matrices.PrescribedOverlap

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def AmbientTest (T : ℝ) (M : Matrix ι ι ℚ) (P : Ambient ι) :=
  frob (P.1.val * M.map (algebraMap ℚ ℝ) * P.1.inv) ≤ T ∧
  IntegralEntries (P.2.val * M.map (algebraMap ℚ (FinRing ℚ)) * P.2.inv)

def IntegerBox (T : ℝ) (A : Matrix ι ι ℚ) :=
  ∀ i j,∃ z : ℤ,(z : ℚ) = A i j ∧ |(z : ℝ)| ≤ T

theorem smallAmbient_test {T : ℝ} (ht : 0 ≤ T) {A : Matrix ι ι ℚ}
    (hn : Fintype.card ι = n) (ha : IntegerBox T A)
    {g : Ambient ι} (hg : smallAmbient n g) :
    AmbientTest ((n+1)*(n*T)*(n+1)) A g := by
  have he : frob (A.map (algebraMap ℚ ℝ)) ≤ n*T := by
    have hh (i j) : |A.map (algebraMap ℚ ℝ) i j| ≤ T := by
      obtain ⟨z,hz,hb⟩ := ha i j
      simp only [Matrix.map_apply,← hz,map_intCast,hb]
    simpa only [hn,← sq,Real.sqrt_sq (Nat.cast_nonneg _)] using frob_le_of_entries ht hh
  have hi : IntegralEntries (A.map (algebraMap ℚ (FinRing ℚ))) := by
    intro i j
    obtain ⟨z,hz,_⟩ := ha i j
    rw [Matrix.map_apply,← hz,map_intCast]
    exact ⟨z,map_intCast _ _⟩
  refine ⟨?_,(hg.2.1.mul hi).mul hg.2.2⟩
  have hb : frob g.1.inv ≤ n+1 := by
    rw [show g.1.inv = g.1.val⁻¹ from (Matrix.inv_eq_left_inv g.1.inv_val).symm]
    exact hg.1.2
  exact (frob_mul_le _ _).trans (mul_le_mul ((frob_mul_le _ _).trans
    (mul_le_mul hg.1.1 he (frob_nonneg _) (by positivity))) hb (frob_nonneg _) (by positivity))

theorem AmbientTest.rotate {T : ℝ} {M : Matrix ι ι ℚ} {P : Ambient ι}
    (d : GL ι ℚ) (h : AmbientTest T M (P * ambientPrincipal _ d⁻¹)) :
    AmbientTest T (d.inv * M * d.val) P := by
  have he {K : Type} [CommRing K] (φ : ℚ →+* K) (g : GL ι K) :
      g.val * (d.inv * M * d.val).map φ * g.inv =
      (g * GeneralLinearGroup.map φ d⁻¹).val * M.map φ *
        (g * GeneralLinearGroup.map φ d⁻¹).inv := by
    rw [Matrix.map_mul,Matrix.map_mul]
    change _ = (g.val * d.inv.map φ) * M.map φ * (d.val.map φ * g.inv)
    simp only [Matrix.mul_assoc]
  unfold AmbientTest
  rw [he,he]
  exact h

end
end Matrices.Prescribed
