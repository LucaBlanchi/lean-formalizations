module

public import Proofs.Witness

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {P : Finset V} {e : Perm V → ℝ} {a r : V}


theorem Reads.row_eq (he : Reads P a e) (ha : a ∈ P) (hr : r ∈ P) (hne : a ≠ r)
    (hs : ∀ σ, e σ = 1 ∨ e σ = -1)
    (sqsum : ∀ σ, pivot P a e σ * pivot P a e σ = (↑(P.card % 2) : ℝ)) :
    (P.card % 2 : ℕ) * (Fintype.card (Perm V) : ℝ) =
      P.card * ((Fintype.card (Perm V) : ℝ) + (P.card - 1 : ℝ) * pair e (shift r a e)) := by
  have h := Finset.sum_congr (s₁ := (univ : Finset (Perm V))) rfl fun σ _ => (sqsum σ).symm
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
  change _ = pair (pivot P a e) (pivot P a e) at h
  rw [he.row_moment ha hr hne hs] at h
  exact h

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S : Finset V} {f g e : Perm V → ℝ} {a b r : V}

theorem pair_triangles_eq (hf : Face S f) (hr : r ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b)
    (flip : ∀ σ, e (σ * swap a b) = -e σ)
    (equality : ∀ σ, 2 * f σ * e σ - 2 * f σ * shift r a e σ - 2 * f σ * shift r b e σ =
      3 - e σ * shift r a e σ - e σ * shift r b e σ + shift r a e σ * shift r b e σ) :
    2 * pair f e = (Fintype.card (Perm V) : ℝ) - pair e (shift r a e) := by
  obtain ⟨a1,b1,ee,ex⟩ := triangle_pairs hf hr ha hb ar br ab flip
  have ht := sum_congr (s₁ := (univ : Finset (Perm V))) rfl fun σ _ => equality σ
  simp_rw [mul_assoc (2 : ℝ), sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ,nsmul_eq_mul] at ht
  change 2 * pair f e - 2 * pair f (shift r a e) - 2 * pair f (shift r b e) =
    _ - pair e (shift r a e) - pair e (shift r b e) + pair (shift r a e) (shift r b e) at ht
  linarith


end
end ProductVolume
