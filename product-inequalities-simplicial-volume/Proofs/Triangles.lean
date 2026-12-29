module

public import Proofs.Tournament

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

/-- Twice the signed contribution of a triangle is bounded by two
on an acyclic triangle and by six on a cyclic triangle. -/
theorem triangle (x a b c : ℝ) (hx : |x| ≤ 1) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    2 * x * a - 2 * x * b - 2 * x * c ≤ 3 - a * b - a * c + b * c := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S : Finset V} {f g e : Perm V → ℝ} {a b r : V}

theorem triangle_pairs (hf : Face S f) (hr : r ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b) (flip : ∀ σ, e (σ * swap a b) = -e σ) :
    pair f (shift r a e) = -pair f e ∧ pair f (shift r b e) = -pair f e ∧
    pair e (shift r a e) = pair e (shift r b e) ∧
    pair (shift r a e) (shift r b e) = -pair e (shift r a e) := by
  have a1 : pair f (shift r a e) = -pair f e := by
    rw [← shift_pair]
    simp [pair, shift,hf.alt _ r a hr ha ar.symm]
  have b1 : pair f (shift r b e) = -pair f e := by
    rw [← shift_pair]
    simp [pair, shift,hf.alt _ r b hr hb br.symm]
  have ee : pair e (shift r a e) = pair e (shift r b e) := by
    simpa [swap_apply_of_ne_of_ne ar.symm br.symm] using
      corr_conj (swap a b) r a (-1) (by norm_num) (fun σ => by simpa using flip σ)
  have ex : pair (shift r a e) (shift r b e) = -pair e (shift r a e) := by
    rw [shift_pair,ee]
    have w (σ : Perm V) : e (σ * swap r a * swap r b) = - e (σ * swap r b) := by
      rw [← flip (σ * swap r b), mul_assoc, mul_assoc,
        mul_swap_eq_swap_mul (swap r b) a b, swap_apply_of_ne_of_ne ar ab,
        swap_apply_right, swap_comm a r]
    simp [pair, shift,w]
  exact ⟨a1,b1,ee,ex⟩

theorem pair_triangles (hf : Face S f) (hr : r ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b)
    (he : ∀ σ, e σ = 1 ∨ e σ = -1) (flip : ∀ σ, e (σ * swap a b) = -e σ) :
    2 * pair f e ≤ (Fintype.card (Perm V) : ℝ) - pair e (shift r a e) := by
  obtain ⟨a1,b1,ee,ex⟩ := triangle_pairs hf hr ha hb ar br ab flip
  have ht := sum_le_sum (s := (univ : Finset (Perm V))) (fun σ _ =>
    triangle (f σ) (e σ) (shift r a e σ) (shift r b e σ) (hf.bound σ)
      (he σ) (he _) (he _))
  simp_rw [mul_assoc (2 : ℝ), sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ,nsmul_eq_mul] at ht
  change 2 * pair f e - 2 * pair f (shift r a e) - 2 * pair f (shift r b e) ≤
    _ - pair e (shift r a e) - pair e (shift r b e) + pair (shift r a e) (shift r b e) at ht
  linarith

/-- The parity-sensitive sharp bound with q+2 being the number of vertices
other than the fixed vertex of the row. -/
theorem row_bound (hf : Face S f) (hg : Face (insert r Sᶜ) g) (hr : r ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b)
    (q : ℕ) (ht : Sᶜ.card = q) :
    2 * (q + 2 : ℝ) * (q + 1 : ℝ) * |cup f g| ≤ (q + 2 : ℝ)^2 - ↑(q % 2) := by
  let P := insert a (insert r Sᶜ)
  let u := tour (insert r Sᶜ) r a b f
  have sign (σ : Perm V) : u σ = 1 ∨ u σ = -1 := orient_value _ _ _
  have c := pair_triangles hf hr ha hb ar br ab sign (tour_flip hf ha hb ar br ab)
  have row := (tour_reads hf a hb br).row (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) ar sign
  have pcard : P.card = q + 2 := by
    unfold P
    rw [card_insert_of_notMem (by simp [ar,ha]), right_card hr,ht]
  have h := pivot_l1 hf hg hr ha hb ar br
  change _ ≤ pair f u at h
  change (P.card % 2 : ℕ) * (Fintype.card (Perm V) : ℝ) ≤
    P.card * ((Fintype.card (Perm V) : ℝ) + (P.card - 1 : ℝ) * pair u (shift r a u)) at row
  rw [pcard, show (q + 2) % 2 = q % 2 by omega, Nat.cast_add, Nat.cast_ofNat] at row
  refine le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card (Perm V) : ℝ) by
    exact_mod_cast Fintype.card_pos)
  have m := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)).trans c)
    (show (0:ℝ) ≤ (q + 2 : ℝ) * (q + 1) by positivity)
  linarith

end
end ProductVolume
