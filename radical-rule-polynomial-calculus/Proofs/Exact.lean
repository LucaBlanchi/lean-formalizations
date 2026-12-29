module
public import Proofs.Pairing

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {r : Bool} {D : ℕ} {P Q : MvPolynomial σ K}

theorem low_degree (h : Derives F true 1 P) : Derives F false 1 P := by
  induction h with
  | input hf d => exact .input hf d
  | zero => exact .zero
  | add _ _ h g => exact h.add g
  | scale c _ h => exact h.scale c
  | var i _ d h => exact h.var i d
  | @root Q _ prem ih =>
    have d := prem.degree
    rw [deg_square] at d
    have e := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
    by_cases h : Q.coeff 0 = 0
    · rw [e,h,map_zero]; exact .zero
    convert ih.scale (Q.coeff 0)⁻¹ using 1
    rw [← C_mul',sq,← mul_assoc,show C (Q.coeff 0)⁻¹ * Q = 1 by
      conv_lhs => rhs; rw [e]
      rw [← map_mul,inv_mul_cancel₀ h,map_one],one_mul]

theorem paired_bound (K M J : Type) [Field K] [Fintype M] [Fintype J] (h : 2 ≤ D)
    (many : Fintype.card M + 2 ≤ 2*D) : Derives (family K M J Unit) false D 1 := by
  classical
  let x : M → MvPolynomial (M × J × Unit) K := blockSum K J Unit
  have linear (i : M) : (x i).totalDegree ≤ 1 := by
    simpa [x] using (block_bound (K := K) (J := J) (T := Unit) i)
  have squares (i : M) : Derives (family K M J Unit) false D (x i^2) := by
    refine .input (.inr (.inl ⟨i,rfl⟩)) ?_
    rw [deg_square]
    exact (Nat.mul_le_mul_left 2 (linear i)).trans h
  refine pair_refutation x linear squares _ Finset.univ 1 Finset.card_univ (by simpa) ?_
  refine .input (.inr (.inr (by simp [diff,x]))) ?_
  exact (diff_degree x linear _ _).trans (by simp; omega)

theorem exact_degree (K : Type) [Field K] [CharZero K] (m l : ℕ)
    (hm : 3 ≤ m) (hl : 2*((m+1)/2)-1 ≤ l) (d : ℕ) :
    (Derives (family K (Fin m) (Fin l) Unit) false d 1 ↔ (m+1)/2 + 1 ≤ d) ∧
    (Derives (family K (Fin m) (Fin l) Unit) true d 1 ↔ 2 ≤ d) := by
  have room : Room K (Fin l) Unit ((m+1)/2) := by
    constructor
    · simp
    · simp; omega
    · simp [Long]; omega
    · exact fun n hn _ => by exact_mod_cast hn.ne'
  have hn := lower (M := Fin m) room (by simp; omega) (by simp; omega)
  constructor
  · constructor
    · intro he; by_contra! h; exact hn (monotone he (by omega))
    · intro h; exact paired_bound _ _ _ (by omega) (by simp; omega)
  constructor
  · intro he
    by_contra! h
    exact hn (monotone (low_degree (monotone he (by omega))) (by omega))
  intro h; exact radical_family (by simpa)

end RadicalPC
