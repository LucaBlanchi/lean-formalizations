module

public import Matrices.GraphResidues
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

variable {l k q r : ℕ} [NeZero q] [NeZero r]
    (c : GraphCode q l k) (Z : Matrix (Fin (l+1)) (Fin (k+1)) ℤ)

def graphNumerator : Matrix (Fin (l+1)) (Fin (k+1)) ℤ :=
  Matrix.of fun i j => ((graphResidue c i j).val : ℤ) + q * Z i j

def graphRational : Matrix (Fin (l+1)) (Fin (k+1)) ℚ :=
  Matrix.of fun i j => ((graphResidue c i j).val : ℚ) / q + Z i j

@[simp] theorem graphNumerator_mod (i : Fin (l+1)) (j : Fin (k+1)) :
    (graphNumerator c Z i j : ZMod q) = graphResidue c i j := by
  simp [graphNumerator]

theorem graphRational_mul (i : Fin (l+1)) (j : Fin (k+1)) :
    (q : ℚ) * graphRational c Z i j = graphNumerator c Z i j := by
  have hn : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [graphRational, graphNumerator, Matrix.of_apply, Int.cast_add, Int.cast_natCast,
    Int.cast_mul, mul_add, mul_div_cancel₀ _ hn]

theorem graphRational_denominator {d : ℕ} {a : ℤ}
    (h : (d : ℚ) * graphRational c Z 0 0 = a) : q ∣ d := by
  have he : (d : ℤ) * graphNumerator c Z 0 0 = (q : ℤ) * a := by
    have hu : (d : ℚ) * graphNumerator c Z 0 0 = (q : ℚ) * a := by
      rw [← graphRational_mul, ← h, mul_left_comm]
    exact_mod_cast hu
  have hm := congrArg (Int.castRingHom (ZMod q)) he
  have hp : (d : ZMod q) * c.1.val = 0 * c.1.val := by
    simpa [graphU] using hm
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) q).mp
    (by simpa using c.1.isUnit.mul_left_inj.mp hp)
  exact_mod_cast hd

theorem graphRational_eq_denominator {c' : GraphCode r l k}
    {Z' : Matrix (Fin (l+1)) (Fin (k+1)) ℤ} (h : graphRational c Z = graphRational c' Z') :
    q = r := by
  apply Nat.dvd_antisymm
  · exact graphRational_denominator c Z (by rw [h]; exact graphRational_mul c' Z' 0 0 :
      (r : ℚ) * graphRational c Z 0 0 = graphNumerator c' Z' 0 0)
  · exact graphRational_denominator c' Z' (by rw [← h]; exact graphRational_mul c Z 0 0 :
      (q : ℚ) * graphRational c' Z' 0 0 = graphNumerator c Z 0 0)

theorem graphRational_injective :
    Function.Injective (fun p : GraphCode q l k × Matrix (Fin (l+1)) (Fin (k+1)) ℤ =>
      graphRational p.1 p.2) := by
  rintro ⟨c,Z⟩ ⟨d,W⟩ h
  change graphRational c Z = graphRational d W at h
  have hnum (i : Fin (l+1)) (j : Fin (k+1)) :
      graphNumerator c Z i j = graphNumerator d W i j := by
    have hh := graphRational_mul c Z i j
    rw [h, graphRational_mul] at hh
    exact_mod_cast hh.symm
  have hc : c = d := by
    apply graphResidue_injective
    ext i j
    rw [← graphNumerator_mod c Z, hnum, graphNumerator_mod]
  subst d
  have hz : Z = W := by
    ext i j
    have hh := Matrix.ext_iff.mpr h i j
    simp only [graphRational, Matrix.of_apply, add_right_inj] at hh
    exact_mod_cast hh
  rw [hz]

end
end Matrices
