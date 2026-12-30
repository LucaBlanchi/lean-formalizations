module

public import Proofs.Trace.Harmonic

/-! Finite free cochain models and their reduced Hilbert cohomology dimensions. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


abbrev Diff (D : Type u) (c : ℕ → ℕ) := ∀ d, Mat D (c d) (c (d+1))
def prev (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => c d

variable {c : ℕ → ℕ}

def prior (a : Diff D c) : ∀ d, Mat D (prev c d) (c d)
  | 0 => 0
  | d+1 => a d

def ComplexUpTo (a : Diff D c) (m : ℕ) :=
  c (m+1) = 0 ∧ ∀ d ≤ m, ∀ i j, ∑ l, prior a d i l * a d l j = 0

def l2 (a : Diff (Alg A) c) (ξ : H) (d : ℕ) :=
  trKer (harm (prior a d) (a d)) ξ

def parity (a : Diff (Alg A) c) (ξ : H) (m ε : ℕ) :=
  ∑ d ∈ degrees m ε, l2 a ξ d

def euler (c : ℕ → ℕ) (m : ℕ) : ℝ := ∑ d ∈ range (m+1), (-1:ℝ)^d * c d

variable (a : Diff (Alg A) c) {L : Dimension (Alg B)} {f : Alg A →⋆ₐ[ℂ] Alg B}

theorem cell_identity (ha : ComplexUpTo a m) (hn : Normalized L η)
    (h : Preserves f ξ η) (d : ℕ) (hd : d ≤ m) :
    (c d : ℝ≥0∞) = l2 a ξ d + L.size (row (lift f.toRingHom (prior a d))).range +
      L.size (row (lift f.toRingHom (a d))).range := by
  rw [← free hn, L.rank_null (row (lift f.toRingHom (a d))),
    ker_coh L (lift_zero f.toRingHom (ha.2 d hd)),
    cohomology_trace _ _ hn h (ha.2 d hd)]
  rfl

theorem finite_l2 (ha : ComplexUpTo a m) (hn : Normalized L η)
    (h : Preserves f ξ η) (d : ℕ) (hd : d ≤ m) : l2 a ξ d ≠ ⊤ := by
  have he := cell_identity a ha hn h d hd
  exact ne_of_lt (lt_of_le_of_lt (show l2 a ξ d ≤ c d by
    conv_rhs => rw [he]
    exact (le_add_right le_rfl).trans (le_add_right le_rfl)) (ENNReal.natCast_lt_top _))

theorem end_range (hn : Normalized L η) {s t : ℕ} (a : Mat (Alg B) s t)
    (he : s = 0 ∨ t = 0) : L.size (row a).range = 0 := by
  apply le_antisymm _ bot_le
  rcases he with he|he
  · have hb := L.decreases (row a).rangeRestrict (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩)
    simpa [free hn,he] using hb
  · have hb := L.monotone (row a).range.subtype (row a).range.subtype_injective
    simpa [free hn,he] using hb

theorem characteristic (ha : ComplexUpTo a m) (hn : Normalized L η)
    (h : Preserves f ξ η) :
    euler c m = ∑ d ∈ range (m+1), (-1:ℝ)^d * (l2 a ξ d).toReal := by
  let r (d : ℕ) := (L.size (row (lift f.toRingHom (prior a d))).range).toReal
  have hr : r 0 = 0 := by unfold r; rw [end_range hn (lift f.toRingHom (prior a 0)) (Or.inl rfl),ENNReal.toReal_zero]
  have hl : r (m+1) = 0 := by unfold r;rw [end_range hn _ (Or.inr ha.1),ENNReal.toReal_zero]
  have he (d : ℕ) (hd : d ≤ m) :
      (c d : ℝ) = (l2 a ξ d).toReal + r d + r (d+1) := by
    have hh := congrArg ENNReal.toReal (cell_identity a ha hn h d hd)
    rw [ENNReal.toReal_natCast,ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨finite_l2 a ha hn h d hd,finite_range hn _⟩) (finite_range hn _),
      ENNReal.toReal_add (finite_l2 a ha hn h d hd) (finite_range hn _)] at hh
    exact hh
  have ht (s : ℕ) (hs : s ≤ m+1) : ∑ d ∈ range s, (-1:ℝ)^d * c d =
      ∑ d ∈ range s, (-1:ℝ)^d * (l2 a ξ d).toReal - (-1:ℝ)^s * r s := by
    induction s with
    | zero => simp [hr]
    | succ d ih =>
      rw [sum_range_succ,sum_range_succ,ih (by omega),he d (by omega),pow_succ]
      ring
  simpa [euler,hl] using ht (m+1) le_rfl

end CapVolume.Trace
