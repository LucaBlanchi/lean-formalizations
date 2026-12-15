module

public import Matrices.AlternatingShear

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}

abbrev AltFrameBox (n : ℕ) (m : Fin r → ℕ) :=
  (j : Fin r) → Fin n → ↥(intInterval ((2*r : ℕ) * (2:ℝ)^m j))

theorem altFrameBox_card (n : ℕ) (m : Fin r → ℕ) :
    Fintype.card (AltFrameBox n m) ≤ ((2*(2*r)+1)^r)^n * 2^(n * ∑ i, m i) := by
  simp only [AltFrameBox, Fintype.card_pi, Fintype.card_coe,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ∏ j : Fin r, ((2*(2*r)+1)*2^m j)^n :=
      Finset.prod_le_prod (fun j _ => Nat.pow_le_pow_left (intInterval_card_dyadic (2*r) (m j)) n)
    _ = _ := by
      rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul 2, Nat.mul_comm (∑ i, m i) n]

def altCoeffDegree (t : ℕ) (m : Fin r → ℕ) (i j : Fin r) : ℕ :=
  if i < j then t - (m i + m j) else 0

def altCoeffPower (t : ℕ) (m : Fin r → ℕ) : ℕ := ∑ i, ∑ j, altCoeffDegree t m i j

abbrev AltCoeffBox (t : ℕ) (m : Fin r → ℕ) :=
  (i j : Fin r) → ↥(intInterval (2 * (2:ℝ)^altCoeffDegree t m i j))

theorem altCoeffBox_card (t : ℕ) (m : Fin r → ℕ) :
    Fintype.card (AltCoeffBox t m) ≤ (5^r)^r * 2^altCoeffPower t m := by
  simp only [AltCoeffBox, Fintype.card_pi, Fintype.card_coe]
  calc
    _ ≤ ∏ i : Fin r, ∏ j : Fin r, 5*2^altCoeffDegree t m i j := by
      apply Finset.prod_le_prod
      intro i _
      apply Finset.prod_le_prod
      intro j _
      simpa using intInterval_card_dyadic 2 (altCoeffDegree t m i j)
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,Finset.prod_pow_eq_pow_sum,altCoeffPower]

def altCoeffEncode {t : ℕ} {m : Fin r → ℕ} (Z : IntSquare r)
    (hz : ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j))) : AltCoeffBox t m :=
  fun i j => ⟨if i < j then Z i j else 0,mem_intInterval.mpr (by
    unfold altCoeffDegree
    split
    · exact hz i j
    · norm_num)⟩

theorem altCoeffEncode_inj {t : ℕ} {m : Fin r → ℕ} {Z W : IntSquare r}
    (ha : AlternatingMatrix Z) (hb : AlternatingMatrix W)
    {hz : ∀ i j, |(Z i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j))}
    {hw : ∀ i j, |(W i j : ℝ)| ≤ 2*(2:ℝ)^(t-(m i+m j))}
    (he : altCoeffEncode Z hz = altCoeffEncode W hw) : Z = W := by
  have hh (i j : Fin r) (h : i < j) : Z i j = W i j := by
    have hu := congrArg Subtype.val (congrFun (congrFun he i) j)
    simpa [altCoeffEncode,h] using hu
  ext i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact hh _ _ hij
  · rw [ha.diag,hb.diag]
  · rw [ha i j,hb i j,hh j i hji]

end
end Matrices
