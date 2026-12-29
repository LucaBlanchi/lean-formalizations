module

public import Proofs.Square

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain Square Equiv
noncomputable section

variable {K : Family} {f : Co K 3} {z : K.obj 5} {i j k l o : Fin 5}

def area (f : Co K 3) (z : K.obj 5) (o i j k l : Fin 5) :=
  pf (tri f z o) i j k l

theorem area_origin (hf : Closed f) (z : K.obj 5) (o i j k l : Fin 5) :
    area f z i o j k l = -area f z o i j k l := by
  have H (s : Fin 5) : tri f z i o s = -tri f z o i s := by
    rw [tri_cycle z i o s, tri_skew z s i o,← tri_cycle z o i s]
  unfold area pf
  rw [H,H,H,←tri_triangle hf z o i k l,←tri_triangle hf z o i j l,←tri_triangle hf z o i j k]
  ring

theorem area_swap1 : area f z o j i k l = -area f z o i j k l := by
  unfold area pf;rw [tri_skew z o j i];ring
theorem area_swap2 : area f z o k j i l = -area f z o i j k l := by
  unfold area pf;rw [tri_skew z o k j,tri_skew z o k i,tri_skew z o j i];ring
theorem area_swap3 : area f z o l j k i = -area f z o i j k l := by
  unfold area pf;rw [tri_skew z o l j,tri_skew z o l k,tri_skew z o l i,
    tri_skew z o k i,tri_skew z o j i];ring

theorem area_swap (hf : Closed f) (z : K.obj 5) (σ : Perm (Fin 5))
    (i j : Fin 5) (ne : i ≠ j) :
    let V (τ : Perm (Fin 5)) := area f z (τ 2) (τ 0) (τ 1) (τ 3) (τ 4)
    V (σ * swap i j) = -V σ := by
  intro V
  have star (a : Perm (Fin 5)) (j : Fin 5) (h : 0 ≠ j) :
      V (a * swap 0 j) = -V a := by
    fin_cases j
    · exact (h rfl).elim
    · exact area_swap1
    · exact area_origin hf z _ _ _ _ _
    · exact area_swap2
    · exact area_swap3
  by_cases hi : 0 = i
  · subst i;exact star _ _ ne
  by_cases hj : 0 = j
  · subst j;rw [swap_comm];exact star _ _ ne.symm
  have e : swap i j = swap (0:Fin 5) i * swap 0 j * swap 0 i := by
    rw [mul_swap_eq_swap_mul (swap 0 i),swap_apply_left,swap_apply_of_ne_of_ne (Ne.symm hj) ne.symm,
      mul_assoc,swap_mul_self,mul_one]
  rw [e,← mul_assoc,← mul_assoc,star _ _ hi,star _ _ hj,star _ _ hi,neg_neg]

theorem signed_invariant {n : ℕ} (u : Perm (Fin n) → ℝ)
    (hu : ∀ σ i j, i ≠ j → u (σ * swap i j) = -u σ)
    (σ : Perm (Fin n)) : sgn σ * u σ = u 1 := by
  induction σ using Perm.swap_induction_on' with
  | one => simp [sgn]
  | mul_swap σ x y h ih =>
    rw [hu _ _ _ h,sgn_mul,show sgn (swap x y) = -1 by simp [sgn,Perm.sign_swap h]]
    linarith

theorem signed_average {n : ℕ} (u : Perm (Fin n) → ℝ)
    (hu : ∀ σ i j, i ≠ j → u (σ * swap i j) = -u σ) :
    (∑ σ, sgn σ * u σ) = mass n * u 1 := by
  simp_rw [signed_invariant u hu]
  rw [sum_const,card_univ,nsmul_eq_mul];rfl

theorem canonical_square (hf : Closed f) (z : K.obj 5) :
    alternating (internal (alternating f) (alternating f)) (basis z) =
    area f z 2 0 1 3 4 / 3 := by
  rw [internal_alt,square_mean]
  have E := signed_average
    (fun σ => area f z (σ 2) (σ 0) (σ 1) (σ 3) (σ 4)) (area_swap hf z)
  have e : 3 * ∑ σ, onePair f z σ = mass 5 * area f z 2 0 1 3 4 := (pf_sum f z).trans E
  have hm := mass_pos 5;field_simp
  linarith

end
end ProductVolume.Singular
