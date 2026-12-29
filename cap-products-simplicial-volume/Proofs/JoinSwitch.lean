module

public import Proofs.JoinSwap

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

def triangle (a : Letter n) (j : Fin n) : ZMod 2 :=
  Lift.bit ((top a).sign (pre j) (left j) (right j))

theorem swap_edge (a : Letter n) (j : Fin n) (x y : Vert n)
    (h : (x ≠ left j ∧ y ≠ left j) ∨ (x ≠ right j ∧ y ≠ right j)) :
    (top a).edge x y = (top (flip j a)).edge (perm j x) (perm j y) := by
  let f := fun l : Fin 2 => if l = 0 then x else y
  have he : (perm j ∘ f) = fun l : Fin 2 => if l = 0 then perm j x else perm j y := by
    funext l; unfold f; simp only [Function.comp_apply]; split <;> rfl
  have h' : (∀ i, f i ≠ left j) ∨ (∀ i, f i ≠ right j) :=
    h.imp (fun hh i => by unfold f; split; exact hh.1; exact hh.2)
      (fun hh i => by unfold f; split; exact hh.1; exact hh.2)
  have hh := swap_restrict a j f h'
  rw [he] at hh
  exact hh.symm

theorem same_pair (a : Letter n) (j : Fin n) :
    (top a).v (StdSimplex.single (right j)) = -(top a).v (StdSimplex.single (left j)) := by
  have h : ∀ i, i ≠ left j → i ≠ right j →
      (StdSimplex.single (R := ℝ) (right j)).weights i = 0 := by
    intro i _ hi
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne hi]
  have h' : (StdSimplex.single (R := ℝ) (left j)).weights (right j) = 0 := by
    rw [StdSimplex.weights_single, Finsupp.single_eq_of_ne]
    simp [left,right]
  have he := swap_vec a j _ (.inr h')
  rw [StdSimplex.map_single, show perm j (left j) = right j from Equiv.swap_apply_left _ _] at he
  exact (flip_neg a j _ h).trans (congrArg Neg.neg he)

theorem switch (a : Letter n) (j : Fin n) : triangle a j + triangle (flip j a) j = 1 := by
  have h₁ : pre j ≠ left j := by simp [pre,left]
  have h₂ : pre j ≠ right j := by simp [pre,right]
  have h₃ : left j ≠ right j := by simp [left,right]
  apply Lift.switch _ _ _ _ _ _ _ _ (same_pair a j)
  · simpa only [perm_pre, show perm j (left j) = right j from Equiv.swap_apply_left _ _] using
      swap_edge a j (pre j) (left j) (.inr ⟨h₂,h₃⟩)
  · simpa only [perm_pre, show perm j (right j) = left j from Equiv.swap_apply_right _ _] using
      swap_edge a j (pre j) (right j) (.inl ⟨h₁,h₃.symm⟩)
  · intro t
    apply flip_neg
    intro i hi hi'
    apply omitted
    intro x
    split
    · exact hi.symm
    · exact hi'.symm

theorem earlier (a : Letter n) (i j : Fin n) (h : i < j) :
    triangle (flip j a) i = triangle a i := by
  have hs (x y : Vert n) (hx : x.val ≤ 2*i.val+2) (hy : y.val ≤ 2*i.val+2) :
      (top a).edge x y = (top (flip j a)).edge x y := by
    have hx₁ : x ≠ left j := by simp only [ne_eq, left,Fin.ext_iff];omega
    have hy₁ : y ≠ left j := by simp only [ne_eq, left,Fin.ext_iff];omega
    have hx₂ : x ≠ right j := by simp only [ne_eq, right,Fin.ext_iff];omega
    have hy₂ : y ≠ right j := by simp only [ne_eq, right,Fin.ext_iff];omega
    simpa only [perm_fixed j _ hx₁ hx₂, perm_fixed j _ hy₁ hy₂] using
      swap_edge a j x y (.inl ⟨hx₁,hy₁⟩)
  unfold triangle Lift.sign
  have hi : (pre i).val ≤ 2*i.val+2 := by simp [pre]
  have hl : (left i).val ≤ 2*i.val+2 := by simp [left]
  rw [hs _ _ hi hl, hs _ _ hl le_rfl, hs _ _ hi le_rfl]

end Join

end
end CapVolume.Projective
