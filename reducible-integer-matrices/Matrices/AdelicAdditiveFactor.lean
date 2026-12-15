module

public import Matrices.AdelicAdditiveStabilizer

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

theorem additiveStabilizer_exists (g : GL (Fin (n+1)) R)
    (hg : ∀ i, g.val i 0 = (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) i 0) :
    ∃ (v : Fin n → R) (Z : GL (Fin n) R), g = additiveStabilizer v Z := by
  let v (i : Fin n) := g.val 0 i.succ
  let Y := g.val.submatrix Fin.succ Fin.succ
  have he : g.val = additiveStabMat v Y := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [v,Y,hg]
  have hu : IsUnit Y.det := by
    rw [← additiveStabMat_det v,← he]
    exact (GeneralLinearGroup.det g).isUnit
  exact ⟨v,GeneralLinearGroup.mk'' Y hu,Units.ext he⟩

theorem additiveStabilizer_factor (g s t : GL (Fin (n+1)) R)
    (h : ∀ i, (g.val * s.val) i 0 = t.val i 0) :
    ∃ (v : Fin n → R) (Z : GL (Fin n) R), g*s = t * additiveStabilizer v Z := by
  have he : ∀ i, (t⁻¹*(g*s)).val i 0 = (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) i 0 := by
    intro i
    change (t.inv * (g.val*s.val)) i 0 = _
    have hh : (t.inv * (g.val*s.val)) i 0 = (t.inv*t.val) i 0 := by
      change (∑ j, t.inv i j * (g.val * s.val) j 0) = ∑ j, t.inv i j * t.val j 0
      simp_rw [h]
    exact hh.trans (by rw [t.inv_val])
  obtain ⟨v,Z,hv⟩ := additiveStabilizer_exists _ he
  exact ⟨v,Z,by rw [← hv,mul_inv_cancel_left]⟩

end
end Matrices
