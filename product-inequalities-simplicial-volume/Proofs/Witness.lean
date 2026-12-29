module

public import Proofs.Score

@[expose] public section
open Finset Equiv
namespace ProductVolume.Round
noncomputable section
variable {N : ℕ} {r a b : Fin N}

def left (r a b : Fin N) (σ : Perm (Fin N)) := tri (σ r) (σ a) (σ b)
def right (a b : Fin N) (σ : Perm (Fin N)) :=
  (Perm.sign σ : ℤ) * balanced (σ a) (σ b)

theorem left_face (ra : r ≠ a) (rb : r ≠ b) (ab : a ≠ b) :
    Face {r,a,b} (left r a b) := by
  refine ⟨?_,?_,?_,fun _ => tri_abs _ _ _⟩
  · intro σ τ h
    rw [left,left,h r (by simp),h a (by simp),h b (by simp)]
  · intro σ i j hi hj ne
    obtain ⟨h,k,l⟩ := tri_flip (σ r) (σ a) (σ b)
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | contradiction | simp [left,swap_apply_def,ra,rb,ab,Ne.symm ra,Ne.symm rb,Ne.symm ab]; grind
  · intro σ j hj
    simp only [mem_insert, mem_singleton,not_or] at hj
    obtain ⟨jr,ja,jb⟩ := hj
    rw [sum_insert (by simp [ra,rb]),sum_insert (by simp [ab]),sum_singleton]
    simp only [left,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne ra.symm (Ne.symm ja),
      swap_apply_of_ne_of_ne rb.symm (Ne.symm jb),swap_apply_of_ne_of_ne ra (Ne.symm jr),
      swap_apply_of_ne_of_ne ab.symm (Ne.symm jb),swap_apply_of_ne_of_ne rb (Ne.symm jr),
      swap_apply_of_ne_of_ne ab (Ne.symm ja),tri]
    rw [edge_skew (σ j) (σ a)]
    ring

theorem right_twist (σ : Perm (Fin N)) : twist (right a b) σ = balanced (σ a) (σ b) := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [right,twist,h]

theorem right_swap (σ : Perm (Fin N)) (x y : Fin N) (ne : x ≠ y) :
    right a b (σ * swap x y) =
      -(Perm.sign σ : ℤ) * balanced (σ (swap x y a)) (σ (swap x y b)) := by
  simp [right, map_mul,Perm.sign_swap ne]

theorem right_local (ab : a ≠ b) (σ τ : Perm (Fin N))
    (h : ∀ i ∈ ({a,b}ᶜ : Finset _), σ i = τ i) :
    right a b σ = right a b τ := by
  have two (i : Fin N) (hi : i = a ∨ i = b) : σ i = τ a ∨ σ i = τ b := by
    obtain ⟨j,hj⟩ := τ.surjective (σ i)
    by_cases ja : j = a
    · exact .inl (ja ▸ hj.symm)
    by_cases jb : j = b
    · exact .inr (jb ▸ hj.symm)
    have ne := σ.injective ((h j (by simp [ja,jb])).trans hj)
    grind
  rcases two a (.inl rfl) with ha|ha <;> rcases two b (.inr rfl) with hb|hb
  · exact False.elim (ab (σ.injective (ha.trans hb.symm)))
  · have eq : σ = τ := by
      apply Equiv.ext; intro i
      by_cases ia : i = a
      · exact ia.symm ▸ ha
      by_cases ib : i = b
      · exact ib.symm ▸ hb
      exact h i (by simp [ia,ib])
    rw [eq]
  · have eq : σ = τ * swap a b := by
      apply Equiv.ext; intro i
      by_cases ia : i = a
      · simpa [ia] using ha
      by_cases ib : i = b
      · simpa [ib] using hb
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne ia ib,h i (by simp [ia,ib])]
    rw [eq,right_swap τ a b ab,swap_apply_left,swap_apply_right,
      balanced_skew (τ b) (τ a),right]
    simp
  · exact False.elim (ab (σ.injective (ha.trans hb.symm)))

theorem right_face (ab : a ≠ b) : Face ({a,b}ᶜ : Finset _) (right a b) := by
  refine ⟨right_local ab,?_,?_,?_⟩
  · intro σ i j hi hj ne
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hi hj
    rw [right_swap σ i j ne,swap_apply_of_ne_of_ne (Ne.symm hi.1) (Ne.symm hj.1),
      swap_apply_of_ne_of_ne (Ne.symm hi.2) (Ne.symm hj.2),right]
    simp
  · intro σ j hj
    simp only [mem_compl,mem_insert,mem_singleton,not_not] at hj
    rcases hj with rfl|rfl
    · have h : (∑ i ∈ ({j,b}ᶜ : Finset _), balanced (σ i) (σ b)) =
          - balanced (σ j) (σ b) := by
        have e := sum_compl_add_sum ({j,b} : Finset _) (fun i => balanced (σ i) (σ b))
        have t : ∑ i, balanced (σ i) (σ b) = 0 := by
          simp_rw [balanced_skew (σ _) (σ b),sum_neg_distrib,
            Equiv.sum_comp σ (fun i => balanced (σ b) i),balanced_sum,neg_zero]
        rw [sum_insert (by simp [ab]),sum_singleton,balanced_zero,add_zero,t] at e
        exact eq_neg_of_add_eq_zero_left e
      have u (i : Fin N) (hi : i ∈ ({j,b}ᶜ : Finset _)) :
          right j b (σ * swap i j) = -(Perm.sign σ : ℤ) * balanced (σ i) (σ b) := by
        simp only [mem_compl,mem_insert,mem_singleton,not_or] at hi
        rw [right_swap _ _ _ hi.1, swap_apply_right,swap_apply_of_ne_of_ne (Ne.symm hi.2) ab.symm]
      rw [sum_congr rfl u,← mul_sum,h,right]
      simp
    · have h : (∑ i ∈ ({a,j}ᶜ : Finset _), balanced (σ a) (σ i)) =
          - balanced (σ a) (σ j) := by
        have e := sum_compl_add_sum ({a,j} : Finset _) (fun i => balanced (σ a) (σ i))
        rw [sum_insert (by simp [ab]),sum_singleton,balanced_zero,zero_add,
          Equiv.sum_comp σ (fun i => balanced (σ a) i),balanced_sum] at e
        exact eq_neg_of_add_eq_zero_left e
      have u (i : Fin N) (hi : i ∈ ({a,j}ᶜ : Finset _)) :
          right a j (σ * swap i j) = -(Perm.sign σ : ℤ) * balanced (σ a) (σ i) := by
        simp only [mem_compl,mem_insert,mem_singleton,not_or] at hi
        rw [right_swap _ _ _ hi.2, swap_apply_right,swap_apply_of_ne_of_ne (Ne.symm hi.1) ab]
      rw [sum_congr rfl u,← mul_sum,h,right]
      simp
  · intro σ; rw [← twist_abs,right_twist]; exact balanced_abs _ _

end
end ProductVolume.Round
