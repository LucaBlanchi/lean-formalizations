module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Finset

theorem int_interval_card_le (s : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ z ∈ s, a ≤ (z:ℝ) ∧ (z:ℝ) ≤ b) : (s.card : ℝ) ≤ b-a+1 := by
  have hc : s.card ≤ (Icc ⌈a⌉ ⌊b⌋).card := card_le_card (by
    intro z hz
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hs z hz).1,Int.le_floor.mpr (hs z hz).2⟩)
  rw [Int.card_Icc,show ⌊b⌋+1-⌈a⌉ = ⌊b⌋-⌈a⌉+1 by omega] at hc
  have hb : (((⌊b⌋-⌈a⌉+1:ℤ).toNat : ℕ):ℝ) ≤ b-a+1 := by
    by_cases hz : 0 ≤ (⌊b⌋-⌈a⌉+1:ℤ)
    · have he : (((⌊b⌋-⌈a⌉+1:ℤ).toNat : ℕ):ℝ) = ((⌊b⌋-⌈a⌉+1:ℤ):ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hz
      rw [he]
      push_cast
      linarith [Int.floor_le b,Int.le_ceil a]
    · rw [Int.toNat_of_nonpos (by omega : (⌊b⌋-⌈a⌉+1:ℤ) ≤ 0)]
      simp only [Nat.cast_zero]
      linarith
  exact (Nat.cast_le (α := ℝ) |>.mpr hc).trans hb

/-- Uniform frequency of one residue inside an integer interval. -/
theorem int_residue_card_le (s : Finset ℤ) (q : ℕ) (hq : 0 < q) (v : ℤ)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ z ∈ s, |(z:ℝ)| ≤ R)
    (hv : ∀ z ∈ s, (z : ZMod q) = (v : ZMod q)) :
    (s.card : ℝ) ≤ 1+2*R/q := by
  classical
  let k : ℤ → ℤ := fun z => (z-v)/(q:ℤ)
  have he (z) (hz : z ∈ s) : (q:ℤ)*k z+v = z := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub v z q).mp (hv z hz).symm
    have hh := Int.ediv_mul_cancel hd
    dsimp [k]
    rw [mul_comm (q:ℤ),hh]
    omega
  have hi : Set.InjOn k (s : Set ℤ) := by
    intro z hz w hw h
    rw [← he z hz,← he w hw,h]
  rw [← card_image_iff.mpr hi]
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hc := int_interval_card_le (s.image k)
    (a := (-R-(v:ℝ))/q) (b := (R-(v:ℝ))/q) (by gcongr; linarith) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      have he' : (q:ℝ)*(k z:ℝ)+(v:ℝ) = (z:ℝ) := by exact_mod_cast he z hz
      rw [div_le_iff₀ hqr,le_div_iff₀ hqr]
      have hb := abs_le.mp (hs z hz)
      constructor <;> nlinarith)
  refine hc.trans_eq ?_
  field_simp
  ring

end Matrices
