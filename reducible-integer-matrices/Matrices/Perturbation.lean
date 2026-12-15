module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Finset.Card

@[expose] public section


namespace Matrices
open Matrix Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- §4. On a diagonal line containing a common irreducible factor, the
trace recovers the original point in the fixed primary stratum. -/
theorem primary_shift_injOn (i : ι) (m : ℕ) (S : Set (Matrix ι ι K))
    (primary : ∀ A ∈ S, ∃ f : K[X], f.Monic ∧ Irreducible f ∧
      A.charpoly = f ^ m ∧ ∀ t : K, f ∣ (A + single i i t).charpoly) :
    Set.InjOn (fun p : Matrix ι ι K × K => p.1 + single i i p.2) (S ×ˢ Set.univ) := by
  rintro ⟨A,t⟩ hA ⟨B,u⟩ hB h
  change A + single i i t = B + single i i u at h
  obtain ⟨f, hf, fi, ha, hd⟩ := primary A hA.1
  obtain ⟨g, hg, gi, hb, _⟩ := primary B hB.1
  have he : A + single i i (t - u) = B := by
    apply add_right_cancel (b := single i i u)
    rw [add_assoc, ← Matrix.single_add, sub_add_cancel, h]
  have dvd := hd (t-u)
  rw [he, hb] at dvd
  have fg : f = g := eq_of_monic_of_associated hf hg
    (fi.associated_of_dvd gi (fi.prime.dvd_of_dvd_pow dvd))
  have : Nonempty ι := ⟨i⟩
  have ht : A.trace = B.trace := by
    rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, ha, hb, fg]
  have hu := congrArg Matrix.trace h
  rw [trace_add, trace_add, trace_single_eq_same, trace_single_eq_same, ht] at hu
  have tu := add_left_cancel hu
  subst u
  exact Prod.ext (add_right_cancel h) rfl

end Matrices
