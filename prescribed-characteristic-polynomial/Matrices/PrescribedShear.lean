module

public import Matrices.SeparationDependence

@[expose] public section

namespace Matrices.Prescribed

open Finset

variable {K : Type*} [Ring K] {r : ℕ} {m : Fin r → ℕ}
    {V M N U P Q : BlockFamily m K} {h : ℕ}

/-- A shear in the (h−1)-th superdiagonal of a primary, compatible with
the diagonal action. -/
structure CentralShear (V M : BlockFamily m K) (h : ℕ) : Prop where
  ge : 2 ≤ h
  supp : ∀ i j : Fin r,i < j → j.val + 1 ≠ i.val + h → V i j = 0
  comm : ∀ i j : Fin r,i < j → V i j * M j j = M i i * V i j

theorem CentralShear.below (s : CentralShear V M h) (d : BlockRecurs V M N)
    (i j : Fin r) (hij : i ≤ j) (hlt : j.val - i.val < h) : N i j = M i j := by
  rcases hij.eq_or_lt with he|he
  · subst j
    exact d.diag i
  have hz : blockShift V M N i j = 0 := by
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hl,hr⟩ := mem_Ioo.mp hk
    rw [s.supp i k hl (by omega),s.supp k j hr (by omega),Matrix.zero_mul,
      Matrix.mul_zero,sub_zero]
  rw [d.upper i j he,s.comm i j he,add_sub_cancel_right,hz,add_zero]

theorem CentralShear.change (s : CentralShear V M h) (d : BlockRecurs V M N)
    (i j l k : Fin r) (hij : j.val = i.val + h)
    (hl : l.val = i.val + 1) (hk : k.val+1 = j.val) :
    N i j - M i j = V i k * M k j - M i l * V l j := by
  have hh := s.ge
  have he : i < j := by omega
  rw [d.upper i j he,s.comm i j he,add_sub_cancel_right,add_sub_cancel_left,
    blockShift,sum_sub_distrib]
  rw [sum_eq_single_of_mem k (mem_Ioo.mpr ⟨by omega,by omega⟩) (by
    intro x hx hne
    rw [s.supp i x (mem_Ioo.mp hx).1 (by omega),Matrix.zero_mul])]
  rw [sum_eq_single_of_mem l (mem_Ioo.mpr ⟨by omega,by omega⟩) (by
    intro x hx hne
    rw [s.supp x j (mem_Ioo.mp hx).2 (by omega),Matrix.mul_zero])]
  rw [s.below d i l (by omega) (by omega)]

/-- Conjugating both sides by the previous unipotent does not change
the first nonzero difference. -/
theorem CentralShear.transport (s : CentralShear V M h) (d : BlockRecurs V M N)
    (p : BlockRecurs U M P) (q : BlockRecurs U N Q)
    (i j l k : Fin r) (hij : j.val = i.val + h)
    (hl : l.val = i.val + 1) (hk : k.val+1 = j.val) :
    Q i j - P i j = V i k * M k j - M i l * V l j := by
  have hh := s.ge
  have he : i < j := by omega
  have ha : AgreeBelow U N U M (j.val-i.val) := by
    intro x y hxy hlt
    exact ⟨rfl,s.below d x y hxy (by omega)⟩
  rw [← s.change d i j l k hij hl hk,q.upper i j he,p.upper i j he,q.shift_congr p ha,
    d.diag,d.diag]
  abel

end Matrices.Prescribed
