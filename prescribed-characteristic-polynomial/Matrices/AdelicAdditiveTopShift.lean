module

public import Matrices.AdelicAdditiveUpperShear

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {K : Type*} [CommRing K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}

theorem top_shift (X : ∀ i : Fin n,
    Matrix (Fin (m (windowL h i.castSucc))) (Fin (m (windowR h i.succ))) K) :
    ∃ V : blockUnipotent m K, ∀ (M : BlockFamily m K) (u : blockUnipotent m K),
      (∀ i j, j < i → M i j = 0) →
      (∀ i j : Fin (n+h+2), i ≤ j → j.val - i.val < h+2 →
        upperConj M (u*V) i j = upperConj M u i j) ∧
      ∀ i : Fin n, upperConj M (u*V) (windowL h i.castSucc) (windowR h i.succ) =
          (X i * M (windowR h i.succ) (windowR h i.succ) -
            M (windowL h i.castSucc) (windowL h i.castSucc) * X i) +
          upperConj M u (windowL h i.castSucc) (windowR h i.succ) := by
  have hh (i j : Fin (n+h+2)) :
      ∃ W : Matrix (Fin (m i)) (Fin (m j)) K,
        (j < i → W = 0) ∧ (i = j → W = blockOne m K i j) ∧
        (i < j → j.val - i.val < h+2 → W = 0) ∧
        ∀ x : Fin n, windowL h x.castSucc = i → windowR h x.succ = j → HEq W (X x) := by
    by_cases h₀ : ∃ x : Fin n,windowL h x.castSucc = i ∧ windowR h x.succ = j
    · obtain ⟨x,rfl,rfl⟩ := h₀
      have he : windowL h x.castSucc < windowR h x.succ := by simp [windowL,windowR];omega
      refine ⟨X x,fun h => False.elim (he.not_ge h.le),fun h => False.elim (he.ne h),
        fun _ h => False.elim (h.not_ge (by simp [windowL,windowR];omega)),?_⟩
      intro y hy _
      have : y = x := Fin.ext (congrArg (fun z : Fin (n+h+2) => z.val) hy)
      subst y
      rfl
    by_cases he : i = j
    · subst j
      refine ⟨blockOne m K i i,fun h => False.elim (lt_irrefl _ h),fun _ => rfl,
        fun h => False.elim (lt_irrefl _ h),?_⟩
      exact fun x hx hy => False.elim (h₀ ⟨x,hx,hy⟩)
    exact ⟨0,fun _ => rfl,fun h => False.elim (he h),fun _ _ => rfl,
      fun x hx hy => False.elim (h₀ ⟨x,hx,hy⟩)⟩
  choose A hA using hh
  have hU : ∀ i j, j < i → A i j = 0 := fun i j => (hA i j).1
  have h1 : ∀ i, A i i = 1 := fun i => ((hA i i).2.1 rfl).trans (blockOne_diag _ _ _)
  let V : blockUnipotent m K := ⟨Matrix.GeneralLinearGroup.mk'' (flattenBlock A)
    (by rw [flattenBlock_unit_det hU h1]; exact isUnit_one),hU,h1⟩
  refine ⟨V⁻¹,?_⟩
  intro M u hM
  have hr : BlockRecurs A (upperConj M u) (upperConj M (u*V⁻¹)) := by
    rw [upperConj_mul]
    have hr' := upperConj_recurs (upperConj M u) V⁻¹ (upperConj_upper M u hM)
    rw [inv_inv] at hr'
    exact hr'
  have hz (i j : Fin (n+h+2)) (hij : j.val - i.val ≤ h+2) :
      blockShift A (upperConj M u) (upperConj M (u*V⁻¹)) i j = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp hk
    rw [(hA i k).2.2.1 hl (by omega),(hA k j).2.2.1 hr (by omega),
      Matrix.zero_mul,Matrix.mul_zero,sub_zero]
  constructor
  · intro i j hij hd
    rcases hij.eq_or_lt with he|he
    · subst j; exact hr.diag i
    rw [hr.upper i j he,hz i j hd.le,(hA i j).2.2.1 he hd,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,sub_zero,add_zero]
  · intro i
    have he : windowL h i.castSucc < windowR h i.succ := by simp [windowL,windowR];omega
    have hx : A (windowL h i.castSucc) (windowR h i.succ) = X i :=
      eq_of_heq ((hA _ _).2.2.2 i rfl rfl)
    rw [hr.upper _ _ he,hz _ _ (by simp [windowL,windowR];omega),hx,
      (upperConj_recurs M u hM).diag,(upperConj_recurs M u hM).diag]
    abel

end
end Matrices.Prescribed
