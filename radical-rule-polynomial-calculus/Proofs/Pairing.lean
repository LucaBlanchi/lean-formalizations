module
public import Proofs.Optimum

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset MvPolynomial
variable {K M σ : Type} [Field K] [DecidableEq M] {F : Set (MvPolynomial σ K)}
variable {D : ℕ} (x : M → MvPolynomial σ K) (linear : ∀ i, (x i).totalDegree ≤ 1)
  (squares : ∀ i, Derives F false D (x i^2))

def diff (S : Finset M) (P : MvPolynomial σ K) := (∑ i ∈ S, x i) * P - P

include linear
omit [DecidableEq M] in
theorem diff_degree (S : Finset M) (P : MvPolynomial σ K) :
    (diff x S P).totalDegree ≤ P.totalDegree + 1 := by
  have he := totalDegree_finsetSum_le (s := S) fun i _ => linear i
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_mul ..).trans (by rw [add_comm]; exact Nat.add_le_add_left he _)) (by omega)

omit [DecidableEq M] in
theorem pair_degree (i j : M) (P : MvPolynomial σ K) :
    ((x i-x j)*P).totalDegree ≤ P.totalDegree+1 :=
  (totalDegree_mul ..).trans ((Nat.add_le_add_right ((totalDegree_sub ..).trans
    (max_le (linear i) (linear j))) _).trans_eq (add_comm ..))

variable {S : Finset M} {P : MvPolynomial σ K}
include squares

omit [DecidableEq M] in
theorem square_times (i : M) (d : P.totalDegree + 2 ≤ D) :
    Derives F false D ((x i)^2 * P) := by
  apply (squares i).times
  have h := linear i
  rw [deg_square]; omega

theorem remove_two (h : Derives F false D (diff x S P))
    (d : P.totalDegree + 2 ≤ D) {i j : M} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    Derives F false D (diff x ((S.erase i).erase j) ((x i-x j)*P)) := by
  have h1 := h.times (x i - x j) ((Nat.add_le_add (diff_degree x linear _ _) (totalDegree_sub ..)).trans
    (by have := linear i; have := linear j; omega))
  have h2 := (square_times x linear squares i d).sub (square_times x linear squares j d)
  convert h1.sub h2 using 1
  unfold diff
  rw [← add_sum_erase S x hi,← add_sum_erase _ x (mem_erase.mpr ⟨ne.symm,hj⟩)]
  ring

theorem remove_one (h : Derives F false D (diff x S P))
    (d : P.totalDegree + 2 ≤ D) {i : M}
    (pairs : ∀ j ∈ S, i ≠ j → Derives F false D ((x i-x j)*P)) :
    Derives F false D (x i*P) := by
  have h1 := h.times (x i) ((Nat.add_le_add (diff_degree x linear _ _) (linear i)).trans d)
  have h2 : ∀ j ∈ S, Derives F false D (x j * (P*x i)) := by
    intro j hj
    by_cases ne : i = j
    · subst j
      convert square_times x linear squares i d using 1; ring
    have hl := (pairs j hj ne).times (x i)
      ((Nat.add_le_add (pair_degree x linear i j P) (linear i)).trans d)
    convert (square_times x linear squares i d).sub hl using 1
    ring
  have all := Derives.sum S _ h2
  rw [← sum_mul] at all
  convert all.sub h1 using 1
  unfold diff; ring

theorem pair_refutation (n : ℕ) (S : Finset M) (P : MvPolynomial σ K) (hs : S.card = n)
    (d : n+2*P.totalDegree+2 ≤ 2*D) (h : Derives F false D (diff x S P)) :
    Derives F false D P := by
  induction n using Nat.strong_induction_on generalizing S P with
  | h n ih =>
    have hx : ∀ i ∈ S, Derives F false D (x i * P) := by
      intro i hi
      have pos := card_pos.mpr ⟨i,hi⟩
      have dd : P.totalDegree+2 ≤ D := by omega
      apply remove_one x linear squares h dd
      intro j hj ne
      refine ih ((S.erase i).erase j).card ?_ _ _ rfl ?_ (remove_two x linear squares h dd hi hj ne)
      · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi]; omega
      have hh := pair_degree x linear i j P
      have he := card_pos.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩⟩
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi]
      rw [card_erase_of_mem hi] at he
      omega
    have all := Derives.sum S _ hx
    rw [← sum_mul] at all
    simpa [diff] using all.sub h

end RadicalPC
