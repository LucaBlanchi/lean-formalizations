module

public import Proofs.Equality

@[expose] public section
open Finset Equiv
namespace ProductVolume.Round
noncomputable section
variable {N : ℕ} {r a b : Fin N}

def direction (t : ℕ) (a b : Fin N) (σ : Perm (Fin N)) := signEdge t (σ a) (σ b)

theorem direction_reads (_ab : a ≠ b) (t : ℕ) :
    Reads ({b}ᶜ : Finset _) a (direction t a b) := by
  intro σ τ h k
  rw [direction,direction,h,k b (by simp)]

theorem pivot_direction (ab : a ≠ b) (t : ℕ) (σ : Perm (Fin N)) :
    pivot ({b}ᶜ : Finset _) a (direction t a b) σ = -row t (σ b) := by
  have step (i : Fin N) (hi : i ∈ ({b}ᶜ : Finset _)) :
      direction t a b (σ * swap a i) = -signEdge t (σ b) (σ i) := by
    simp only [mem_compl,mem_singleton] at hi
    rw [direction,Perm.mul_apply,Perm.mul_apply,swap_apply_left,
      swap_apply_of_ne_of_ne ab.symm (Ne.symm hi), se_skew]
  unfold pivot
  rw [sum_congr rfl step,sum_neg_distrib]
  have e := sum_compl_add_sum ({b} : Finset _) (fun i => signEdge t (σ b) (σ i))
  rw [sum_singleton,show signEdge t (σ b) (σ b) = 0 by simp [signEdge], add_zero,
      Equiv.sum_comp σ (fun i => signEdge t (σ b) i)] at e
  exact congrArg Neg.neg e

theorem direction_value (ra : r ≠ a) (rb : r ≠ b) (ab : a ≠ b)
    (t : ℕ) (ht : t = N/2 ∨ t = (N-1)/2) :
    2 * ↑(N-1) * (↑(N-1) - 1 : ℝ) * pair (left r a b) (direction t a b) =
    ((↑(N-1) : ℝ)^2 - ↑((N-1) % 2)) * Fintype.card (Perm (Fin N)) := by
  let e := direction t a b
  have flip (σ : Perm (Fin N)) : e (σ * swap a b) = -e σ := by
    simp [e,direction,se_skew t (σ b) (σ a)]
  have score_eq (σ : Perm (Fin N)) :
      2 * left r a b σ * e σ - 2 * left r a b σ * shift r a e σ -
      2 * left r a b σ * shift r b e σ =
      3 - e σ * shift r a e σ - e σ * shift r b e σ + shift r a e σ * shift r b e σ := by
    have sc := score_zero (N:=N) t (by omega) (σ r) (σ a) (σ b)
      (σ.injective.ne ra) (σ.injective.ne ab) (σ.injective.ne rb)
    simp only [shift,e,direction,left,Perm.mul_apply,swap_apply_right,
      swap_apply_of_ne_of_ne rb.symm ab.symm,swap_apply_of_ne_of_ne ra.symm ab]
    exact sub_eq_zero.mp sc
  have ht' := pair_triangles_eq (r:=r) (a:=a) (b:=b) (left_face ra rb ab) (by simp) (by simp)
    (by simp) ra.symm rb.symm ab flip score_eq
  have pc : ({b}ᶜ : Finset (Fin N)).card = N-1 := by rw [card_compl,card_singleton,Fintype.card_fin]
  have he := (direction_reads ab t).row_eq (by simp [ab]) (by simp [rb]) ra.symm
    (fun σ => se_unit t _ _ (σ.injective.ne ab)) (fun σ => by
      rw [pivot_direction ab,neg_mul_neg,row_sq _ ht,pc])
  rw [pc] at he
  have h := congrArg (fun x : ℝ => ↑(N-1) * (↑(N-1) - 1 : ℝ) * x) ht'
  unfold e at h
  linarith

theorem sharp (ra : r ≠ a) (rb : r ≠ b) (ab : a ≠ b) :
    2 * ↑(N-1) * (↑(N-1) - 1 : ℝ) * cup (left r a b) (right a b) =
      (↑(N-1) : ℝ)^2 - ↑((N-1) % 2) := by
  have h₁ := direction_value ra rb ab (N/2) (.inl rfl)
  have h₂ := direction_value ra rb ab ((N-1)/2) (.inr rfl)
  have h : pair (left r a b) (twist (right a b)) =
      (pair (left r a b) (direction (N/2) a b) +
        pair (left r a b) (direction ((N-1)/2) a b)) / 2 := by
    unfold pair
    rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun σ _ => by rw [right_twist,balanced,direction,direction]; ring
  change _ * (pair (left r a b) (twist (right a b)) / _) = _
  rw [h,← mul_div_assoc,div_eq_iff (by positivity)]
  linarith

theorem attain (q : ℕ) {S : Finset (Fin N)} (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S) :
    ∃ f g : Perm (Fin N) → ℝ, Face S f ∧ Face (insert r Sᶜ) g ∧
      2 * (q + ↑(q % 2) + 1 : ℝ) * cup f g = (q + ↑(q % 2) + 2 : ℝ) := by
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp (show (S.erase r).card = 2 by
    rw [card_erase_of_mem hr,hS])
  obtain ⟨ar,ha⟩ := mem_erase.mp (show a ∈ S.erase r by simp [h])
  obtain ⟨br,hb⟩ := mem_erase.mp (show b ∈ S.erase r by simp [h])
  have hs : S = {r,a,b} := by rw [← h,insert_erase hr]
  have hs' : insert r Sᶜ = ({a,b}ᶜ : Finset _) := by
    ext x; simp [hs]; grind
  refine ⟨left r a b,right a b,hs.symm ▸ left_face ar.symm br.symm ab,
    hs'.symm ▸ right_face ab,?_⟩
  have hc := card_add_card_compl S
  rw [Fintype.card_fin] at hc
  have e := sharp ar.symm br.symm ab
  rw [show N-1 = q + 2 by omega,show (q+2)%2=q%2 by omega,Nat.cast_add,Nat.cast_ofNat] at e
  rcases (show q%2=0 ∨ q%2=1 by omega) with h|h
  · rw [h,Nat.cast_zero] at e ⊢
    apply mul_left_cancel₀ (show (q:ℝ) + 2 ≠ 0 by positivity)
    linarith
  · rw [h,Nat.cast_one] at e ⊢
    apply mul_left_cancel₀ (show (q:ℝ) + 1 ≠ 0 by positivity)
    linarith

end
end ProductVolume.Round
