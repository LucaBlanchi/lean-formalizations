module

public import Matrices.NoLinear

@[expose] public section


namespace Matrices
noncomputable section

/-- The integral matrix underlying a rational matrix in either counting region. -/
def regionIntegerMatrix {n : ℕ} {b : Body} {T : ℝ}
    (A : {A : Mat n // InRegion b T A}) : Matrix (Fin n) (Fin n) ℤ :=
  A.property.integer_lift.choose

@[simp] theorem regionIntegerMatrix_map {n : ℕ} {b : Body} {T : ℝ}
    (A : {A : Mat n // InRegion b T A}) :
    (regionIntegerMatrix A).map (algebraMap ℤ ℚ) = A.val :=
  A.property.integer_lift.choose_spec

theorem regionIntegerMatrix_injective {n : ℕ} {b : Body} {T : ℝ} :
    Function.Injective (@regionIntegerMatrix n b T) := by
  intro A B h
  apply Subtype.ext
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ =>
    M.map (algebraMap ℤ ℚ)) h
  simpa only [regionIntegerMatrix_map] using hm

theorem regionIntegerMatrix_bound {n : ℕ} {b : Body} {T : ℝ}
    (A : {A : Mat n // InRegion b T A}) (i j : Fin n) :
    |((regionIntegerMatrix A i j : ℤ) : ℝ)| ≤ T := by
  obtain ⟨z, hz, hb⟩ := A.property.1 i j
  have he := congrArg (fun M : Mat n => M i j) (regionIntegerMatrix_map A)
  have he' : (regionIntegerMatrix A i j : ℚ) = z := he.trans hz
  have hez : regionIntegerMatrix A i j = z := Int.cast_injective he'
  simpa only [hez] using hb

end
end Matrices
