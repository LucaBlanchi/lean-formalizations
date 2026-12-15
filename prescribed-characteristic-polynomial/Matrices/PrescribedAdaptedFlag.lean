module

public import Matrices.PrescribedAdaptedGL

@[expose] public section

namespace Matrices.Prescribed
open Matrix Module Submodule
noncomputable section
set_option maxHeartbeats 1300000
variable {r n : ℕ} (m : Fin r → ℕ)

theorem adaptedGL_flag (h : ∑ i,m i = n)
    (b : (BlockIndex m → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (W : ℕ → Submodule ℚ (Fin n → ℚ))
    (hb : ∀ l x,b x ∈ W l ↔ ∀ s : Fin r,l ≤ s.val → ∀ i,x ⟨s,i⟩ = 0)
    (a : ℕ) :
    rationalHeight (colsFlag m (glReindex (orderedBlockIndex m) (adaptedGL m h b)) a) =
      rationalHeight (W a) := by
  subst n
  let e := orderedBlockIndex m
  let γ := glReindex e (adaptedGL m rfl b)
  have hc (j) : γ.val.col (e j) = b (Pi.single j 1) := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    change (adaptedGL m rfl b).val (e.symm (e i)) (e.symm (e j)) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
    have h := adaptedGL_apply m rfl b (Pi.single j 1) i
    rw [mulVec_single_one] at h
    exact h
  change rationalHeight (colsFlag m γ a) = _
  congr 1
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [hc]
    apply (hb _ _).mpr
    intro s hs i
    apply Pi.single_eq_of_ne
    intro he
    subst j
    have hh : s.val < a := by
      change (flagLevel m (e ⟨s,i⟩)).val < a at hj
      simpa [e,flagLevel] using hj
    exact hs.not_gt hh
  intro y hy
  obtain ⟨x,rfl⟩ := b.surjective y
  have hx : x = ∑ j : BlockIndex m,x j • Pi.single j (1 : ℚ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hx,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  by_cases hj : j.1.val < a
  · apply Submodule.smul_mem
    rw [← hc]
    apply subset_span
    refine ⟨e j,?_,rfl⟩
    change (flagLevel m (e j)).val < a
    simpa [e,flagLevel] using hj
  rw [(hb a x).mp hy j.1 (le_of_not_gt hj) j.2,zero_smul]
  exact zero_mem _

end
end Matrices.Prescribed
