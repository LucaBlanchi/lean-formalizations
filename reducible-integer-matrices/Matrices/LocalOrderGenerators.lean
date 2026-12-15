module

public import Matrices.LocalOrderOver

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

/-- On each copy of a monogenic order, iterates of the top coefficient
generate the dual. No assumption on the last column of the operator is needed. -/
theorem dual_generates {a k : ℕ} {S : Type} [AddCommGroup S]
    (b : Basis (Fin a × Fin (k+1)) ℤ S) (u : S →ₗ[ℤ] S)
    (hu : ∀ i (j : Fin k),u (b (i,j.castSucc)) = b (i,j.succ)) :
    Generates u.dualMap.toAddMonoidHom (fun i => b.dualBasis (i,Fin.last k)) := by
  intro H h hv
  have aux (w : Dual ℤ S) (hw : ∀ i j,b.dualBasis (i,j) ∈ H ∨ w (b (i,j)) = 0) : w ∈ H := by
    rw [← b.dualBasis.sum_repr w]
    apply H.sum_mem
    rintro ⟨i,j⟩ _
    rw [Basis.dualBasis_repr]
    rcases hw i j with ht | ht
    · exact H.zsmul_mem ht _
    · rw [ht,zero_smul]
      exact H.zero_mem
  have all (i : Fin a) (j : Fin (k+1)) : b.dualBasis (i,j) ∈ H := by
    induction j using Fin.reverseInduction with
    | last => exact hv i
    | cast j ih =>
      have hh : u.dualMap (b.dualBasis (i,j.succ)) ∈ H := h ih
      have hd : u.dualMap (b.dualBasis (i,j.succ)) - b.dualBasis (i,j.castSucc) ∈ H := by
        apply aux
        intro l t
        cases t using Fin.lastCases with
        | last => exact Or.inl (hv l)
        | cast t =>
          right
          rw [LinearMap.sub_apply,LinearMap.dualMap_apply,hu]
          simp [Finsupp.single_apply]
      simpa only [sub_sub_cancel] using H.sub_mem hh hd
  exact top_unique fun w _ => aux w (fun i j => Or.inl (all i j))

end
end Matrices.LocalOrder
