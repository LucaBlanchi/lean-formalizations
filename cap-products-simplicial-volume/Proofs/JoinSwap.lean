module

public import Proofs.JoinCoords

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

def perm (j : Fin n) : Equiv.Perm (Vert n) := Equiv.swap (left j) (right j)

theorem perm_fixed (j : Fin n) (x : Vert n) (h : x ≠ left j) (h' : x ≠ right j) :
    perm j x = x := Equiv.swap_apply_of_ne_of_ne h h'

theorem perm_pre (j : Fin n) : perm j (pre j) = pre j := by
  apply perm_fixed <;> simp only [pre,left,right,ne_eq,Fin.ext_iff] <;> omega

theorem swap_vec (a : Letter n) (j : Fin n) (t : Body (2*n))
    (h : t.weights (left j) = 0 ∨ t.weights (right j) = 0) :
    joinVec (flip j a) (StdSimplex.map (perm j) t) = joinVec a t := by
  have hw (i : Vert n) : (StdSimplex.map (perm j) t).weights i = t.weights (perm j i) := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]
    simp [perm]
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [first,first,hw,perm_fixed j 0]
    all_goals (simp only [left,right,ne_eq,Fin.ext_iff,Fin.val_zero]; omega)
  | succ k =>
    rw [later,later,hw,hw]
    by_cases hkj : k = j
    · subst k
      simp only [perm, Equiv.swap_apply_left, Equiv.swap_apply_right, flip, ite_true,
        toggle_not, arc_swap _ _ h, neg_mul_neg]
    · have h₁ : perm j (left k) = left k := by
        apply perm_fixed <;> simp only [left,right,ne_eq,Fin.ext_iff] <;> omega
      have h₂ : perm j (right k) = right k := by
        apply perm_fixed <;> simp only [left,right,ne_eq,Fin.ext_iff] <;> omega
      rw [h₁,h₂,show flip j a k = a k by simp [flip,hkj]]

theorem swap_restrict (a : Letter n) (j : Fin n) (f : Fin (k+1) → Vert n)
    (h : (∀ i, f i ≠ left j) ∨ ∀ i, f i ≠ right j) :
    (top (flip j a)).restrict (perm j ∘ f) = (top a).restrict f := by
  apply Lift.ext
  funext t
  change joinVec _ (StdSimplex.map _ t) = joinVec _ (StdSimplex.map _ t)
  rw [StdSimplex.map_comp]
  apply swap_vec
  exact h.imp (fun hl => omitted f _ hl t) (fun hr => omitted f _ hr t)

theorem equal_on (a b : Letter n) (t : Body (2*n))
    (h : ∀ j, a j ≠ b j → t.weights (left j) = 0 ∧ t.weights (right j) = 0) :
    joinVec a t = joinVec b t := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ k =>
    rw [later, later]
    by_cases hk : a k = b k
    · rw [hk]
    · simp [arc, (h k hk).1, (h k hk).2]

theorem flip_neg (a : Letter n) (j : Fin n) (t : Body (2*n))
    (h : ∀ i, i ≠ left j → i ≠ right j → t.weights i = 0) :
    joinVec a t = -joinVec (flip j a) t := by
  ext i
  change joinVec a t i = -(joinVec (flip j a) t i)
  cases i using Fin.cases with
  | zero =>
    have h₀ := h 0 (by simp [left]) (by simp [right])
    simp [h₀]
  | succ k =>
    by_cases hkj : k = j
    · subst k; simp [flip,toggle_not]
    · have h₁ := h (left k) (by simp [left,Fin.ext_iff];omega)
        (by simp [left,right,Fin.ext_iff];omega)
      have h₂ := h (right k) (by simp [left,right,Fin.ext_iff];omega)
        (by simp [right,Fin.ext_iff];omega)
      simp [h₁,h₂,arc]

end Join

end
end CapVolume.Projective
