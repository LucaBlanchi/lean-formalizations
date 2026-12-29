module

public import Proofs.JoinSwap

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

def opposite (a : Letter n) : Letter n := fun i => !(a i)

theorem opposite_ne (a : Letter (n+1)) : opposite a ≠ a := by
  intro he
  have hh := congrFun he 0
  change (!(a 0)) = a 0 at hh
  simp at hh

theorem flip_ne (a : Letter n) (j : Fin n) : flip j a ≠ a := by
  intro he
  have hh := congrFun he j
  simp [flip] at hh

theorem end_swap (a : Letter (n+1)) :
    face (n := 2*n+1) 0 (top (opposite a)).down = face (n := 2*n+1) 0 (top a).down := by
  unfold face
  rw [Lift.restrict_down,Lift.restrict_down,Lift.down_eq]
  intro t
  let f : Fin (2*n+2) → Vert (n+1) := (skip (2*n+1) 0).toOrderHom
  have h := omitted f 0 (by
    intro i hi
    have := congrArg Fin.val hi
    change (if i.val < 0 then i.val else i.val+1) = 0 at this
    simp at this) t
  have he : joinVec (opposite a) (StdSimplex.map f t) = (-1 : ℂ) • joinVec a (StdSimplex.map f t) := by
    rw [neg_one_smul]
    ext i
    change joinVec (opposite a) _ i = -(joinVec a _ i)
    cases i using Fin.cases with
    | zero => rw [first,first,h];simp
    | succ i => simp [opposite,toggle_not]
  change proj (joinVec (opposite a) (StdSimplex.map f t)) = proj (joinVec a (StdSimplex.map f t))
  rw [he, proj_scale (by simp : (-1:ℂ) ≠ 0)]

theorem pair_swap (a : Letter (n+1)) (j : Fin (n+1)) :
    face (n := 2*n+1) (2*j.val+2) (top (flip j a)).down =
      face (n := 2*n+1) (2*j.val+1) (top a).down := by
  let f : Fin (2*n+2) → Vert (n+1) := (skip (2*n+1) (2*j.val+1)).toOrderHom
  let g : Fin (2*n+2) → Vert (n+1) := (skip (2*n+1) (2*j.val+2)).toOrderHom
  have hf i : (f i).val = (if i.val < 2*j.val+1 then i.val else i.val+1) := rfl
  have hg i : (g i).val = (if i.val < 2*j.val+2 then i.val else i.val+1) := rfl
  have hn (i) : f i ≠ left j := by
    simp only [ne_eq, Fin.ext_iff, hf, left]
    split <;> omega
  have he : g = perm j ∘ f := by
    funext i
    rw [Function.comp_apply]
    by_cases h : f i = right j
    · have h' := congrArg Fin.val h
      rw [hf] at h'
      change _ = 2*j.val+2 at h'
      rw [h, show perm j (right j) = left j from Equiv.swap_apply_right _ _]
      apply Fin.ext
      rw [hg]
      change _ = 2*j.val+1
      split_ifs at * <;> omega
    · rw [perm_fixed j _ (hn i) h]
      simp only [Fin.ext_iff,right,hf] at h
      rw [Fin.ext_iff,hg,hf]
      split_ifs at * <;> omega
  unfold face
  rw [Lift.restrict_down, Lift.restrict_down]
  change ((top (flip j a)).restrict g).down = ((top a).restrict f).down
  rw [he, swap_restrict _ _ _ (.inl hn)]

end Join

end
end CapVolume.Projective
