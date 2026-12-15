module

public import Matrices.FrobEntry

@[expose] public section


namespace Matrices

theorem frob_submatrix_equiv {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (A : Matrix ι' κ' ℝ) (e : ι ≃ ι') (f : κ ≃ κ') :
    frob (A.submatrix e f) = frob A := by
  unfold frob
  congr 1
  change (∑ i : ι, ∑ j : κ, (A (e i) (f j))^2) = ∑ i : ι', ∑ j : κ', (A i j)^2
  have hi (i : ι) : (∑ j : κ, (A (e i) (f j))^2) = ∑ j : κ', (A (e i) j)^2 :=
    f.sum_comp (fun j => (A (e i) j)^2)
  rw [Finset.sum_congr rfl (fun i _ => hi i)]
  exact e.sum_comp (fun i => ∑ j : κ', (A i j)^2)
end Matrices
