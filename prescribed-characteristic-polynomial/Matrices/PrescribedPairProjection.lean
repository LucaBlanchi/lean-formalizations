module

public import Matrices.PrescribedProjection
public import Matrices.BlockTriangular

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix Module
noncomputable section

variable {m : ℕ} {d : Fin m → ℕ} {s t : Fin m}

def pairIndex (d : Fin m → ℕ) (s t : Fin m) :
    Fin (d s) ⊕ Fin (d t) → BlockIndex d := Sum.elim (fun i => ⟨s,i⟩) (fun i => ⟨t,i⟩)

def pairInclusion (d : Fin m → ℕ) (s t : Fin m) :=
  (1 : Matrix (BlockIndex d) (BlockIndex d) ℚ).submatrix id (pairIndex d s t)

theorem pair_left (hst : t.val = s.val+1)
    (x : Fin (d s) ⊕ Fin (d t) → ℚ) (i : Fin (d s)) :
    (pairInclusion d s t *ᵥ x) ⟨s,i⟩ = x (Sum.inl i) := by
  have hn : s ≠ t := by omega
  simp [pairInclusion,pairIndex,mulVec,dotProduct,Fintype.sum_sum_type,one_apply,hn]

theorem pair_right (hst : t.val = s.val+1)
    (x : Fin (d s) ⊕ Fin (d t) → ℚ) (i : Fin (d t)) :
    (pairInclusion d s t *ᵥ x) ⟨t,i⟩ = x (Sum.inr i) := by
  have hn : t ≠ s := by omega
  simp [pairInclusion,pairIndex,mulVec,dotProduct,Fintype.sum_sum_type,one_apply,hn]

theorem pair_other {u : Fin m} (hs : u ≠ s) (ht : u ≠ t)
    (x : Fin (d s) ⊕ Fin (d t) → ℚ) (i : Fin (d u)) :
    (pairInclusion d s t *ᵥ x) ⟨u,i⟩ = 0 := by
  simp [pairInclusion,pairIndex,mulVec,dotProduct,Fintype.sum_sum_type,one_apply,hs,ht]

set_option maxHeartbeats 600000 in
theorem pair_projection {M : Matrix (BlockIndex d) (BlockIndex d) ℚ}
    (hu : ∀ i j,j < i → unpackBlock M i j = 0)
    (hst : t.val = s.val+1)
    {p q : ℚ[X]} (hp : p.Separable)
    (hB : aeval (unpackBlock M s s) p = 0)
    (hC : aeval (unpackBlock M t t) p = 0)
    (h₁ : ∀ x : BlockIndex d → ℚ,(∀ i : Fin m,s ≤ i → ∀ j,x ⟨i,j⟩ = 0) → aeval M q *ᵥ x = 0)
    (h₂ : ∀ x,aeval M (p*q) *ᵥ x = 0 → ∀ j,x ⟨t,j⟩ = 0) :
    Function.Injective (interProjection hp hB hC (unpackBlock M s t)).mulVec := by
  let D := pairInclusion d s t
  let P := fromBlocks (unpackBlock M s s) (unpackBlock M s t) 0 (unpackBlock M t t)
  have he : M * D = M.submatrix id (pairIndex d s t) := by
    ext i j
    simp [D,pairInclusion,mul_apply,one_apply]
  have hts : s < t := by omega
  have hh : aeval M q * (D * P - M * D) = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec]
    apply h₁
    intro i hi j
    rw [he,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Pi.sub_apply]
    apply sub_eq_zero.mpr
    by_cases h : i=s
    · subst i;rw [show D = pairInclusion d s t from rfl,pair_left hst]
      simp [P,fromBlocks,mulVec,dotProduct,Fintype.sum_sum_type,pairIndex,unpackBlock]
    by_cases h' : i=t
    · subst i;rw [show D = pairInclusion d s t from rfl,pair_right hst]
      simp [P,fromBlocks,mulVec,dotProduct,Fintype.sum_sum_type,pairIndex,unpackBlock,
        show ∀ a b,M ⟨t,a⟩ ⟨s,b⟩ = 0 from fun a b => congrArg (fun X => X a b) (hu t s hts)]
    rw [show D = pairInclusion d s t from rfl,pair_other h h']
    simp [mulVec,dotProduct,Fintype.sum_sum_type,pairIndex,
      show ∀ a b,M ⟨i,a⟩ ⟨s,b⟩ = 0 from fun a b => congrArg (fun X => X a b) (hu i s (by omega)),
      show ∀ a b,M ⟨i,a⟩ ⟨t,b⟩ = 0 from fun a b => congrArg (fun X => X a b) (hu i t (by omega))]
  apply adjacent_injective hp hB hC M 0 (aeval M q * D)
  · have hc : M * aeval M q = aeval M q * M :=
      intertwine_aeval (X := M) (B := M) (C := M) rfl q
    rw [pow_zero,Matrix.one_mul,← Matrix.mul_assoc M,hc,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_sub]
    exact hh
  intro x y heq
  have hh' : aeval M (p*q) *ᵥ (D *ᵥ (Sum.elim (0 : Fin (d s) → ℚ) x - Sum.elim (0 : Fin (d s) → ℚ) y)) = 0 := by
    rw [map_mul,Matrix.mulVec_mulVec,Matrix.mulVec_sub]
    exact sub_eq_zero.mpr (by simpa only [zero_add,pow_one,← Matrix.mul_assoc] using heq)
  funext j
  have hu' := h₂ _ hh' j
  rw [show D = pairInclusion d s t from rfl,pair_right hst,Pi.sub_apply] at hu'
  exact sub_eq_zero.mp hu'

end
end Matrices.Prescribed
