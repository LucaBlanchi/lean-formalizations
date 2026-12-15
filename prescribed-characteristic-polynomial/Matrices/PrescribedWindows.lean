module

public import Matrices.PrescribedShear
public import Matrices.BlockTriangular

@[expose] public section

namespace Matrices.Prescribed

variable {K : Type*} [Field K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}

def windowL (h : ℕ) (i : Fin (n+1)) : Fin (n+h+2) := ⟨i.val,by omega⟩
def windowR (h : ℕ) (i : Fin (n+1)) : Fin (n+h+2) := ⟨i.val+h+1,by omega⟩

theorem window_shear (M : BlockFamily m K)
    (v : ∀ i : Fin (n+1), Matrix (Fin (m (windowL h i))) (Fin (m (windowR h i))) K)
    (hv : ∀ i,v i * M (windowR h i) (windowR h i) = M (windowL h i) (windowL h i) * v i) :
    ∃ V : BlockFamily m K, (∀ i j,j < i → V i j = 0) ∧ (∀ i,V i i = 1) ∧
      CentralShear V M (h+2) ∧ ∀ i,V (windowL h i) (windowR h i) = v i := by
  have hh (i j : Fin (n+h+2)) :
      ∃ W : Matrix (Fin (m i)) (Fin (m j)) K,
        (j < i → W = 0) ∧ (i = j → W = blockOne m K i j) ∧
        (i < j → j.val+1 ≠ i.val+(h+2) → W = 0) ∧ (i < j → W*M j j = M i i*W) ∧
        ∀ x : Fin (n+1), windowL h x = i → windowR h x = j → HEq W (v x) := by
    by_cases h₀ : ∃ x : Fin (n+1),windowL h x = i ∧ windowR h x = j
    · obtain ⟨x,rfl,rfl⟩ := h₀
      have he : windowL h x < windowR h x := by simp [windowL,windowR]
      refine ⟨v x,fun h => False.elim (he.not_ge h.le),fun h => False.elim (he.ne h),
        fun _ h => False.elim (h (by simp [windowL,windowR];omega)),fun _ => hv x,?_⟩
      intro y hy _
      have : y = x := Fin.ext (congrArg (fun z : Fin (n+h+2) => z.val) hy)
      subst y
      rfl
    by_cases he : i = j
    · subst j
      refine ⟨blockOne m K i i,fun h => False.elim (lt_irrefl _ h),fun _ => rfl,
        fun h => False.elim (lt_irrefl _ h),fun h => False.elim (lt_irrefl _ h),?_⟩
      exact fun x hx hy => False.elim (h₀ ⟨x,hx,hy⟩)
    exact ⟨0,fun _ => rfl,fun h => False.elim (he h),fun _ _ => rfl,fun _ => by simp,
      fun x hx hy => False.elim (h₀ ⟨x,hx,hy⟩)⟩
  choose V hV using hh
  exact ⟨V,fun i j => (hV i j).1,fun i => ((hV i i).2.1 rfl).trans (blockOne_diag _ _ _),
    ⟨by omega,fun i j => (hV i j).2.2.1,fun i j => (hV i j).2.2.2.1⟩,
    fun i => eq_of_heq ((hV _ _).2.2.2.2 i rfl rfl)⟩

end Matrices.Prescribed
