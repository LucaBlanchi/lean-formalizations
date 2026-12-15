module

public import Matrices.AlternatingFactor
public import Matrices.QuarticTransfer
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n r : ℕ}

def alternatingShell (x : ℝ) := Nat.log 2 ⌊x⌋₊

theorem alternatingShell_mono : Monotone alternatingShell :=
  Nat.log_monotone.comp Nat.floor_mono

theorem alternatingShell_le {x : ℝ} (hx : 1 ≤ x) : (2:ℝ)^alternatingShell x ≤ x := by
  have hh : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  refine le_trans ?_ (Nat.floor_le (zero_le_one.trans hx))
  exact_mod_cast Nat.pow_log_le_self 2 (show ⌊x⌋₊ ≠ 0 by omega)

theorem alternatingShell_lt (x : ℝ) : x < 2*(2:ℝ)^alternatingShell x := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  rw [pow_succ'] at hh
  by_cases hx : 0 ≤ x
  · unfold alternatingShell; exact_mod_cast (Nat.floor_lt hx).mp hh
  · exact (lt_of_not_ge hx).trans (by positivity)

theorem alternatingShell_ge {x : ℝ} {a : ℕ} (h : (2:ℝ)^a ≤ x) :
    a ≤ alternatingShell x := by
  by_contra! hn
  have hh := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hn
  rw [pow_succ'] at hh
  exact (alternatingShell_lt x).not_ge (hh.trans h)

abbrev AltSpace (n r : ℕ) := {P : Submodule ℚ (Fin n → ℚ) // finrank ℚ P = r}

namespace AltSpace
def basis (P : AltSpace n r) := Classical.choice (alternatingBasis_exists P.val P.property)
def shell (P : AltSpace n r) : Fin r → ℕ := alternatingShell ∘ P.basis.L

theorem shell_mono (P : AltSpace n r) : Monotone P.shell :=
  alternatingShell_mono.comp P.basis.mono

theorem column_bound (P : AltSpace n r) (j i) :
    |(P.basis.B j i : ℝ)| ≤ 2*(2:ℝ)^P.shell i :=
  (P.basis.bound j i).trans (alternatingShell_lt _).le

theorem column_span (P : AltSpace n r) :
    span ℚ (Set.range (P.basis.B.map (Int.castRingHom ℚ)).col) = P.val := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact P.basis.mem i
  · refine (rationalSection_span P.val).symm.le.trans (span_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨c,rfl,_⟩ := P.basis.lift z hz
    rw [← Matrix.range_mulVecLin]
    refine ⟨castRatVec (Fin r) c, ?_⟩
    exact funext fun i => ((Int.castRingHom ℚ).map_mulVec P.basis.B c i).symm

theorem column_rank (P : AltSpace n r) : (P.basis.B.map (Int.castRingHom ℚ)).rank = r := by
  rw [Matrix.rank_eq_finrank_span_cols,P.column_span,P.property]

end AltSpace

theorem intInterval_card_dyadic (a m : ℕ) :
    (intInterval (a * (2:ℝ)^m)).card ≤ (2*a+1)*2^m := by
  have he : ⌊a * (2:ℝ)^m⌋ = ((a*2^m : ℕ) : ℤ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, ← Nat.cast_mul]
    exact Int.floor_natCast _
  rw [intInterval,he,Int.card_Icc]
  have h : 0 < (2:ℕ)^m := by positivity
  simp only [add_mul,one_mul,mul_assoc]
  omega

end
end Matrices
