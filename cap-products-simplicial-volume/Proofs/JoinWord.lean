module

public import Proofs.JoinSwitch

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

theorem prefix_agree (a b : Letter n) (i : Fin n) (h : ∀ j ≤ i, a j = b j) :
    triangle a i = triangle b i := by
  have hs (x y : Vert n) (hx : x.val ≤ 2*i.val+2) (hy : y.val ≤ 2*i.val+2) :
      (top a).edge x y = (top b).edge x y := by
    apply Lift.ext
    funext t
    apply equal_on
    intro j hj
    have hij : i < j := lt_of_not_ge (fun h' => hj (h j h'))
    constructor <;> apply omitted <;> intro k <;> split <;>
      simp only [ne_eq, left, right, Fin.ext_iff] <;> omega
  unfold triangle Lift.sign
  have hi : (pre i).val ≤ 2*i.val+2 := by simp [pre]
  have hl : (left i).val ≤ 2*i.val+2 := by simp [left]
  rw [hs _ _ hi hl, hs _ _ hl le_rfl, hs _ _ hi le_rfl]

theorem triangle_injective (n : ℕ) : Function.Injective (triangle (n := n)) := by
  intro a b he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra hn
    have hw : triangle (flip i a) i = triangle b i := by
      apply prefix_agree
      intro j hj
      rcases hj.eq_or_lt with rfl | hj'
      · simp only [flip, ite_true]
        revert hn
        cases a j <;> cases b j <;> decide
      · rw [flip, ite_eq_right hj'.ne, ih _ hj']
    have hh := switch a i
    rw [hw, he] at hh
    exact (by decide : ∀ z : ZMod 2, z+z ≠ 1) _ hh

theorem triangle_sum (n : ℕ) :
    ∑ a : Letter n, ∏ j : Fin n, triangle a j = 1 := by
  have hc : Fintype.card (Letter n) = Fintype.card (Fin n → ZMod 2) := by
    simp [Letter,ZMod.card]
  have hs := (Fintype.bijective_iff_injective_and_card triangle).mpr
    ⟨triangle_injective n,hc⟩
  obtain ⟨a,ha⟩ := hs.2 (fun _ => 1)
  rw [sum_eq_single a]
  · simp [ha]
  · intro b _ hb
    have he : ∃ j, triangle b j = 0 := by
      by_contra! hz
      apply hb
      apply hs.1
      rw [ha]
      funext j
      exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ (hz j)
    obtain ⟨i,hi⟩ := he
    exact prod_eq_zero (mem_univ i) hi
  · simp

end Join

end
end CapVolume.Projective
