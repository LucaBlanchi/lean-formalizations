module

public import Matrices.AdelicAdditiveAdjacentMean

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {K : Type*} [Field K] {r : ℕ} {m : Fin (r+1) → ℕ}
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) K)
    (Z : ∀ i : Fin r, Matrix (Fin (m i.castSucc)) (Fin (m i.succ)) K)

theorem reference_exists :
    ∃ M : BlockFamily m K, (∀ i, M i i = B i) ∧ (∀ i : Fin r, M i.castSucc i.succ = Z i) := by
  have H (i j : Fin (r+1)) :
      ∃ W : Matrix (Fin (m i)) (Fin (m j)) K, (i=j → HEq W (B i)) ∧
        ∀ k : Fin r, k.castSucc=i → k.succ=j → HEq W (Z k) := by
    by_cases he : i=j
    · subst j
      refine ⟨B i,fun _ => HEq.rfl,?_⟩
      intro k hi hj
      exact False.elim ((show k.castSucc < k.succ by simp).ne (hi.trans hj.symm))
    by_cases h : j.val = i.val+1
    · let k : Fin r := ⟨i.val,by omega⟩
      have hi : k.castSucc = i := rfl
      have hj : k.succ = j := Fin.ext h.symm
      suffices ∀ x : Fin r, ∃ W : Matrix (Fin (m x.castSucc)) (Fin (m x.succ)) K,
          (x.castSucc=x.succ → HEq W (B x.castSucc)) ∧
          ∀ l : Fin r, l.castSucc=x.castSucc → l.succ=x.succ → HEq W (Z l) by
        rw [← hi,← hj]
        exact this k
      intro x
      refine ⟨Z x,fun h => False.elim ((show x.castSucc < x.succ by simp).ne h),?_⟩
      intro l hl _
      have : l=x := Fin.ext (congrArg (fun z : Fin (r+1) => z.val) hl)
      subst l
      rfl
    exact ⟨0,fun h => False.elim (he h),fun k hi hj => False.elim (h (by rw [← hi,← hj]; rfl))⟩
  choose M hM using H
  exact ⟨M,fun i => eq_of_heq ((hM i i).1 rfl),fun i => eq_of_heq ((hM _ _).2 i rfl rfl)⟩

theorem reference_offset (M : BlockFamily m K) (hB : ∀ i, M i i = B i)
    (hZ : ∀ i : Fin r, M i.castSucc i.succ = Z i)
    (hs : ∀ i j : Fin r, i < j →
      OffsetStep (B i.castSucc) (B i.succ) (B j.castSucc) (B j.succ) (Z i) (Z j)) :
    OffsetConditions M := by
  intro i j k l hij hjk hkl
  let x : Fin r := ⟨i.val,by omega⟩
  let y : Fin r := ⟨k.val,by omega⟩
  have hx : j = x.succ := Fin.ext hij
  have hy : l = y.succ := Fin.ext hkl
  rw [hx,hy,show i = x.castSucc from rfl,show k = y.castSucc from rfl]
  rw [hB,hB,hB,hB,hZ,hZ]
  exact hs x y (show i.val < k.val by omega)

theorem reference_member (M : BlockFamily m K) (hB : ∀ i, M i i = B i)
    (hZ : ∀ i : Fin r, M i.castSucc i.succ = Z i)
    (N : BlockFamily m K) (hu : ∀ i j, j < i → N i j = 0) (hd : ∀ i, N i i = B i)
    (hz : ∀ i : Fin r, N i.castSucc i.succ - Z i ∈ LinearMap.range (sylvester (B i.castSucc) (B i.succ))) :
    ∃ z : Truncated M (r+1+1), z.val = N := by
  refine ⟨⟨N,hu,fun i => (hd i).trans (hB i).symm,?_,fun i j h => False.elim (by omega)⟩,rfl⟩
  intro i j hij
  let x : Fin r := ⟨i.val,by omega⟩
  have hx : j = x.succ := Fin.ext hij
  rw [hx,show i=x.castSucc from rfl,hZ,hd,hd]
  obtain ⟨P,hP⟩ := hz x
  change P * B x.succ - B x.castSucc * P = N x.castSucc x.succ - Z x at hP
  refine ⟨P,?_⟩
  rw [add_sub_assoc,hP]
  abel

end
end Matrices.Prescribed
