module

public import Proofs.Defs

@[expose] public section

namespace ProductVolume.Square

variable {a b c d e f : ℝ}

/-- After a cyclic permutation and a sign change, b is least and a,c are
nonnegative. The three triangle inequalities used depend on the sign of b. -/
theorem corner (ha : a ≤ 1) (hc : c ≤ 1)
    (he : e ≤ 1) (hf : f ≤ 1) (h₁ : a+d-b ≤ 1) (h₂ : a+e-c ≤ 1)
    (h₃ : d+f-e ≤ 1) (lb : -1 ≤ b) (A : 0 ≤ a) (C : 0 ≤ c)
    (ba : b ≤ a) (bc : b ≤ c) :
    a*f - b*e + c*d ≤ 5/4 := by
  rcases le_total 0 b with B|B
  · nlinarith only [mul_le_mul_of_nonneg_left h₃ B,
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr bc),
      mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ba),
      mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1+b-a by linarith),
      mul_le_mul_of_nonneg_left ha B, sq_nonneg (b - 1/2)]
  · rcases le_total a c with h|h
    · nlinarith only [mul_le_mul_of_nonneg_left hf A,
        mul_le_mul_of_nonneg_left h₁ C, mul_le_mul_of_nonpos_left he B,
        mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr hc),
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc), sq_nonneg (c-1/2)]
    · nlinarith only [mul_le_mul_of_nonneg_left hf A,
        mul_le_mul_of_nonneg_left h₁ C, mul_le_mul_of_nonpos_left h₂ B,
        mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr ha),
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha), sq_nonneg (a-1/2)]

variable {V : Type*} {x : V → V → ℝ}
structure Admissible (x : V → V → ℝ) : Prop where
  skew : ∀ i j, x i j = -x j i
  unit : ∀ i j, |x i j| ≤ 1
  tri : ∀ i j k, |x i j + x j k - x i k| ≤ 1

def pf (x : V → V → ℝ) (i j k l : V) :=
  x i j * x k l - x i k * x j l + x i l * x j k

theorem Admissible.neg (h : Admissible x) : Admissible (fun i j => -x i j) where
  unit i j := by simpa only [abs_neg] using h.unit i j
  skew i j := congrArg Neg.neg (h.skew i j)
  tri i j k := by
    rw [show -x i j + -x j k - -x i k = -(x i j + x j k - x i k) by ring, abs_neg]
    exact h.tri _ _ _

theorem Admissible.minimal (h : Admissible x) (i j k l : V)
    (A : 0 ≤ x i j) (C : 0 ≤ x i l) (ba : x i k ≤ x i j) (bc : x i k ≤ x i l) :
    pf x i j k l ≤ 5/4 :=
  corner (abs_le.mp (h.unit i j)).2 (abs_le.mp (h.unit i l)).2
    (abs_le.mp (h.unit j l)).2 (abs_le.mp (h.unit k l)).2
    (abs_le.mp (h.tri i j k)).2 (abs_le.mp (h.tri i j l)).2
    (abs_le.mp (h.tri j k l)).2 (abs_le.mp (h.unit i k)).1 A C ba bc

theorem Admissible.rotate (h : Admissible x) (i j k l : V) :
    pf x i j k l = pf x i k l j := by
  unfold pf
  rw [h.skew l j,h.skew k j];ring

theorem Admissible.majority (h : Admissible x) (i j k l : V)
    (A : 0 ≤ x i j) (C : 0 ≤ x i l) : pf x i j k l ≤ 5/4 := by
  rcases le_total (x i j) (x i l) with r|r
  · rcases le_total (x i k) (x i j) with s|s
    · exact h.minimal _ _ _ _ A C s (s.trans r)
    · rw [h.rotate,h.rotate i k l j]; exact h.minimal _ _ _ _ C (A.trans s) r s
  · rcases le_total (x i k) (x i l) with s|s
    · exact h.minimal _ _ _ _ A C (s.trans r) s
    · rw [h.rotate]; exact h.minimal _ _ _ _ (C.trans s) A s r

theorem Admissible.same (h : Admissible x) (i j k l : V)
    (u : 0 ≤ x i j ↔ 0 ≤ x i l) : pf x i j k l ≤ 5/4 := by
  by_cases a : 0 ≤ x i j
  · exact h.majority _ _ _ _ a (u.mp a)
  have := h.neg.majority i j k l (neg_nonneg.mpr (le_of_not_ge a))
    (neg_nonneg.mpr (le_of_not_ge (mt u.mpr a)))
  simpa only [pf,neg_mul_neg] using this

theorem Admissible.bound (h : Admissible x) (i j k l : V) : pf x i j k l ≤ 5/4 := by
  by_cases u : 0 ≤ x i j ↔ 0 ≤ x i l
  · exact h.same _ _ _ _ u
  rw [h.rotate]
  by_cases v : 0 ≤ x i k ↔ 0 ≤ x i j
  · exact h.same _ _ _ _ v
  rw [h.rotate]
  apply h.same
  tauto

theorem Admissible.absolute (h : Admissible x) (i j k l : V) : |pf x i j k l| ≤ 5/4 := by
  refine abs_le.mpr ⟨?_,h.bound _ _ _ _⟩
  have B := h.bound i k j l
  unfold pf at B ⊢
  rw [h.skew k j] at B
  linarith

end ProductVolume.Square
