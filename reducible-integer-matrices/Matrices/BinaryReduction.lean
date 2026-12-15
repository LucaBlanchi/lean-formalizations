module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace Matrices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure BinaryReduced (u v : E) : Prop where
  nz : u ≠ 0
  strip : 2 * |inner ℝ u v| ≤ ‖u‖^2
  length : ‖u‖ ≤ ‖v‖

structure BinaryStrict (u v : E) : Prop where
  nz : u ≠ 0
  strip : 2 * |inner ℝ u v| < ‖u‖^2
  length : ‖u‖ < ‖v‖

variable {u v : E}

theorem BinaryStrict.reduced (h : BinaryStrict u v) : BinaryReduced u v :=
  ⟨h.nz,h.strip.le,h.length.le⟩

private theorem binary_integer_gap (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ (a:ℝ)^2 + (b:ℝ)^2 - |(a:ℝ)*b| := by
  have hh : (1:ℤ) ≤ a^2+b^2-|a*b| := by
    have hp : 0 < a^2+b^2 := by rcases h with ha|hb <;> positivity
    have h₁ := sq_nonneg (a-b)
    have h₂ := sq_nonneg (a+b)
    rw [abs_eq_max_neg]
    rcases max_choice (a*b) (-(a*b)) with h|h <;> rw [h] <;> nlinarith
  exact_mod_cast hh

theorem BinaryReduced.lower (h : BinaryReduced u v) (a b : ℤ) (h₀ : a ≠ 0 ∨ b ≠ 0) :
    ‖u‖^2 + (b:ℝ)^2*(‖v‖^2-‖u‖^2) ≤ ‖a • u + b • v‖^2 := by
  have h₁ := mul_le_mul_of_nonneg_right (binary_integer_gap a b h₀) (sq_nonneg ‖u‖)
  have h₂ := mul_le_mul_of_nonneg_left h.strip (abs_nonneg ((a:ℝ)*b))
  have h₃ := neg_abs_le ((a:ℝ)*b*inner ℝ u v)
  rw [abs_mul] at h₃
  rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b,
    norm_add_sq_real, norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  linarith

theorem BinaryReduced.minimum (h : BinaryReduced u v) (a b : ℤ) (h₀ : a ≠ 0 ∨ b ≠ 0) :
    ‖u‖ ≤ ‖a • u + b • v‖ := by
  have hs : 0 ≤ ‖v‖^2-‖u‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h.length _)
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hs)).trans
    (h.lower a b h₀)) (norm_nonneg _)

theorem BinaryStrict.shortest (h : BinaryStrict u v) (a b : ℤ)
    (hz : a • u + b • v ≠ 0) (hm : ‖a • u + b • v‖ ≤ ‖u‖) :
    a • u + b • v = u ∨ a • u + b • v = -u := by
  have hb : b = 0 := by
    by_contra hb
    have hp := mul_pos (sq_pos_of_ne_zero (show (b : ℝ) ≠ 0 by exact_mod_cast hb))
      (sub_pos.mpr (pow_lt_pow_left₀ h.length (norm_nonneg u) (by decide : 2 ≠ 0)))
    linarith [h.reduced.lower a b (.inr hb),pow_le_pow_left₀ (norm_nonneg _) hm 2]
  subst b
  simp only [zero_smul,add_zero] at hz hm ⊢
  have ha : a ≠ 0 := by rintro rfl; simp at hz
  rw [← Int.cast_smul_eq_zsmul ℝ a,norm_smul, Real.norm_eq_abs] at hm
  have hh : |(a:ℝ)| ≤ 1 := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h.nz)).mp (by rwa [one_mul])
  have hh' : |a| ≤ 1 := by exact_mod_cast hh
  rw [abs_le] at hh'
  rcases (show a = 1 ∨ a = -1 by omega) with rfl|rfl <;> simp


open Submodule
variable {x y : E}

theorem BinaryReduced.no_relation (h : BinaryReduced u v) (a b : ℤ)
    (hz : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  by_contra! hne
  have hh := h.minimum a b (by tauto)
  rw [hz,norm_zero] at hh
  exact (norm_pos_iff.mpr h.nz).not_ge hh

theorem BinaryReduced.minimum_span (h : BinaryReduced u v)
    (hx : x ∈ span ℤ ({u,v} : Set E)) (h₀ : x ≠ 0) : ‖u‖ ≤ ‖x‖ := by
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hx
  apply h.minimum
  by_contra! he
  simp [he] at h₀

private theorem binary_strip_unique (h : BinaryStrict u v) (a : ℤ)
    (ht : 2 * |inner ℝ u (a • u + v)| ≤ ‖u‖^2) : a = 0 := by
  by_contra ha
  have h₁ : 1 ≤ |(a : ℝ)| := by
    have hh : 1 ≤ |a| := by rw [le_abs]; omega
    exact_mod_cast hh
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖u‖)
  have he : |inner ℝ u (a • u + v) - inner ℝ u v| = |(a:ℝ)| * ‖u‖^2 := by
    rw [inner_add_right,add_sub_cancel_right,← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
      real_inner_self_eq_norm_sq,abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]
  have h₃ := abs_sub (inner ℝ u (a • u + v)) (inner ℝ u v)
  rw [he] at h₃
  linarith [h.strip]

private theorem binary_second (h : BinaryStrict u v)
    (hy : y ∈ span ℤ ({u,v} : Set E)) (hv : v ∈ span ℤ ({u,y} : Set E))
    (ht : 2 * |inner ℝ u y| ≤ ‖u‖^2) : y = v ∨ y = -v := by
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hy
  obtain ⟨c,d,he⟩ := mem_span_pair.mp hv
  have hb : d*b = 1 := by
    have hh : (c+d*a) • u + (d*b-1) • v = 0 := by
      rw [add_smul,sub_smul,one_smul,mul_smul,mul_smul,← add_sub_assoc,add_assoc,
        ← smul_add,he,sub_self]
    exact sub_eq_zero.mp (h.reduced.no_relation _ _ hh).2
  rcases Int.isUnit_eq_one_or (isUnit_of_dvd_one (show b ∣ 1 from ⟨d,(mul_comm b d).trans hb |>.symm⟩)) with hb'|hb'
  · subst b
    rw [one_smul] at ht ⊢
    rw [binary_strip_unique h a ht,zero_smul,zero_add]
    exact Or.inl rfl
  · subst b
    rw [neg_smul,one_smul] at ht ⊢
    have hn : BinaryStrict u (-v) := ⟨h.nz,by simpa using h.strip,by simpa using h.length⟩
    rw [binary_strip_unique hn a ht,zero_smul,zero_add]
    exact Or.inr rfl

theorem BinaryStrict.unique_signs (h : BinaryStrict u v) (h' : BinaryReduced x y)
    (he : span ℤ ({u,v} : Set E) = span ℤ ({x,y} : Set E)) :
    (x = u ∨ x = -u) ∧ (y = v ∨ y = -v) := by
  have hx : x ∈ span ℤ ({u,v} : Set E) := by rw [he]; exact subset_span (by simp)
  have hy : y ∈ span ℤ ({u,v} : Set E) := by rw [he]; exact subset_span (by simp)
  have hv : v ∈ span ℤ ({x,y} : Set E) := by rw [← he]; exact subset_span (by simp)
  have hs : x = u ∨ x = -u := by
    obtain ⟨a,b,hab⟩ := mem_span_pair.mp hx
    have hm := h'.minimum_span (x := u) (by rw [← he]; exact subset_span (by simp)) h.nz
    rw [← hab] at hm ⊢
    exact h.shortest a b (hab ▸ h'.nz) hm
  refine ⟨hs,binary_second h hy ?_ ?_⟩
  · rcases hs with rfl|hs
    · exact hv
    · rw [hs] at hv
      obtain ⟨c,d,hcd⟩ := mem_span_pair.mp hv
      exact mem_span_pair.mpr ⟨-c,d,by simpa using hcd⟩
  · rcases hs with rfl|hs
    · exact h'.strip
    · simpa [hs] using h'.strip

end Matrices
