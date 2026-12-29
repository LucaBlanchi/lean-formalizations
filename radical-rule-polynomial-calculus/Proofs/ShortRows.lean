module
public import Proofs.Pairing
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
variable {D w : ℕ}
local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K
variable {σ : Type} {F : Set (MvPolynomial σ K)}
local notation "A" => MvPolynomial σ K
variable (x : J → MvPolynomial σ K) (lin : ∀ i, (x i).totalDegree ≤ 1)
  (boole : ∀ i, Derives F false D (x i ^ 2 - x i))

theorem cancel_c {P : A} {c : K} (hc : c ≠ 0) (h : Derives F false D (C c * P)) :
    Derives F false D P := by
  rw [C_mul'] at h
  simpa [hc,smul_smul] using h.scale c⁻¹

def rel (S : Finset J) (c : K) (P : A) := ((∑ i ∈ S, x i) + C c) * P

variable {S : Finset J} {P : MvPolynomial σ K} {c : K}
include lin
omit [DecidableEq J] [Fintype J] in
theorem rel_degree (S : Finset J) (c : K) (P : A) :
    (rel x S c P).totalDegree ≤ P.totalDegree + 1 := by
  have he := totalDegree_finsetSum_le (s := S) fun i _ => lin i
  exact (totalDegree_mul ..).trans ((Nat.add_le_add_right ((totalDegree_add ..).trans
    (max_le he (by simp))) _).trans_eq (add_comm ..))

include boole
omit [DecidableEq J] [Fintype J] in
theorem bool_times (i : J) (d : P.totalDegree + 2 ≤ D) :
    Derives F false D ((x i^2-x i) * P) := by
  apply (boole i).times
  have h := lin i
  apply (Nat.add_le_add_right (totalDegree_sub ..) _).trans
  rw [deg_square]; omega

omit [Fintype J] in
theorem rel_pair (h : Derives F false D (rel x S c P))
    (d : P.totalDegree + 2 ≤ D) {i j : J} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    Derives F false D (rel x ((S.erase i).erase j) (c+1) ((x i-x j)*P)) := by
  have h1 := h.times (x i - x j) ((Nat.add_le_add (rel_degree x lin _ _ _) (totalDegree_sub ..)).trans
    (by have := lin i; have := lin j; omega))
  have h2 := (bool_times x lin boole i d).sub (bool_times x lin boole j d)
  convert h1.sub h2 using 1
  unfold rel
  rw [map_add,map_one,← add_sum_erase S x hi,← add_sum_erase _ x (mem_erase.mpr ⟨ne.symm,hj⟩)]
  ring

omit [DecidableEq J] [Fintype J] in
theorem rel_single (h : Derives F false D (rel x S c P)) (hc : (S.card : K) + c ≠ 0)
    (d : P.totalDegree + 2 ≤ D) {i : J}
    (pairs : ∀ j ∈ S, i ≠ j → Derives F false D ((x i-x j)*P)) :
    Derives F false D (x i*P) := by
  have h1 := h.times (x i) ((Nat.add_le_add (rel_degree x lin _ _ _) (lin i)).trans d)
  have h2 : ∀ j ∈ S, Derives F false D (x j * (P*x i) - x i*P) := by
    intro j hj
    by_cases ne : i = j
    · subst j
      convert bool_times x lin boole i d using 1; ring
    have hl := (pairs j hj ne).times (x i)
      ((Nat.add_le_add (pair_degree x lin i j P) (lin i)).trans d)
    convert (bool_times x lin boole i d).sub hl using 1
    ring
  have all := Derives.sum S _ h2
  rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul] at all
  apply cancel_c hc
  convert h1.sub all using 1
  unfold rel
  rw [map_add,map_natCast]; ring


omit [Fintype J] in
theorem short_linear [CharZero K] (n : ℕ) (S : Finset J) (P : A) (hs : S.card = n)
    (d : n+2*P.totalDegree+2 ≤ 2*D) (m : ℕ) (hm : 0 < m)
    (h : Derives F false D (rel x S (m:K) P)) : Derives F false D P := by
  induction n using Nat.strong_induction_on generalizing S P m with
  | h n ih =>
    have hx : ∀ i ∈ S, Derives F false D (x i * P) := by
      intro i hi
      have pos := card_pos.mpr ⟨i,hi⟩
      have dd : P.totalDegree+2 ≤ D := by omega
      have hn : (S.card:K) + m ≠ 0 := by
        rw [← Nat.cast_add]
        exact Nat.cast_ne_zero.mpr (by omega)
      apply rel_single x lin boole h hn dd
      intro j hj ne
      refine ih ((S.erase i).erase j).card ?_ _ _ rfl ?_ (m+1) (by omega) ?_
      · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi]; omega
      · have hh := pair_degree x lin i j P
        have he := card_pos.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩⟩
        rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi]
        rw [card_erase_of_mem hi] at he
        omega
      rw [Nat.cast_add,Nat.cast_one]
      exact rel_pair x lin boole h dd hi hj ne
    have all := Derives.sum S _ hx
    rw [← sum_mul] at all
    apply cancel_c (Nat.cast_ne_zero.mpr hm.ne' : (m:K) ≠ 0)
    simpa [rel,add_mul] using h.sub all

end RadicalPC.Substitution
