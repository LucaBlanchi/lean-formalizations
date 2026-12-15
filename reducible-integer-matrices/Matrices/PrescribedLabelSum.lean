module

public import Matrices.PrescribedLabels

@[expose] public section

namespace Matrices.Prescribed
open Module Polynomial Finset
noncomputable section
variable {n r : ℕ}

theorem active_sum (w : Columns n r) (f : Fin r → Fin n → ℕ)
    (hf : ∀ i j,w i j = 0 → f i j = 0) :
    ∑ s,f (primary w s) (depth w s) = ∑ i,∑ j,f i j := by
  let g (z : Fin r ×ₗ Fin n) := f (ofLex z).1 (ofLex z).2
  let h (z : Fin r ×ₗ Fin n) := 0 < w (ofLex z).1 (ofLex z).2
  let : DecidablePred h := fun z => inferInstanceAs (Decidable (0 < w (ofLex z).1 (ofLex z).2))
  calc
    _ = ∑ z : Active w,g z.val :=
      Fintype.sum_equiv (activeIso w).toEquiv _ _ fun _ => rfl
    _ = ∑ z ∈ univ.filter h,g z := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    _ = ∑ z,g z := sum_subset (filter_subset _ _) (fun z hz h' => hf _ _
      (Nat.eq_zero_of_not_pos fun h => h' (mem_filter.mpr ⟨hz,h⟩)))
    _ = ∑ z : Fin r × Fin n,f z.1 z.2 :=
      Fintype.sum_equiv ofLex _ _ fun _ => rfl
    _ = _ := Fintype.sum_prod_type _

namespace Factors
variable (F : Factors n r) {A : Mat n} {w : Columns n r}

theorem dims_sum (ha : A.charpoly = F.poly) (hw : F.profile A = w) :
    ∑ s,F.dims w s = n := by
  refine (active_sum w (fun i j => (F.p i).natDegree * w i j)
    (fun i j h => by rw [h,mul_zero])).trans ?_
  rw [← hw]
  exact F.weight ha

theorem countActive_le (ha : A.charpoly = F.poly) (hw : F.profile A = w) :
    countActive w ≤ n := by
  have hh : ∑ _s : Fin (countActive w),1 ≤ ∑ s,F.dims w s :=
    sum_le_sum (fun s _ => F.dims_pos w s)
  simpa [F.dims_sum ha hw] using hh

end Factors
end
end Matrices.Prescribed
