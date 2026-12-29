module
public import Proofs.ShortRows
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
variable (z : J → T → MvPolynomial σ K) (lin : ∀ i k, (z i k).totalDegree ≤ 1)
  (boole : ∀ i k, Derives F false D (z i k ^ 2 - z i k))

def miss (s : Finset J) (f : J → T) : A := ∏ i ∈ s, (1-z i (f i))

omit [DecidableEq J] [Fintype J] in
theorem prod_bound {f : J → A} (s : Finset J) (d : ∀ i, (f i).totalDegree ≤ 1) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd ..).trans ?_
  simpa using sum_le_sum (s := s) (fun i _ => d i)

include lin
omit [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T] in
theorem miss_degree (s : Finset J) (f : J → T) : (miss z s f).totalDegree ≤ s.card :=
  prod_bound s fun _ => (totalDegree_sub ..).trans (max_le (by simp) (lin _ _))

omit [DecidableEq J] [Fintype J] [Fintype T] in
theorem product_line (i : J) (P : A) (s : Finset T) (hd : P.totalDegree + s.card ≤ D)
    (lines : ∀ k, Derives F false D ((1-z i k)*P)) :
    Derives F false D ((1-∏ k ∈ s, z i k)*P) := by
  induction s using Finset.induction_on with
  | empty => simp;exact .zero
  | @insert k s hk ih =>
    rw [card_insert_of_notMem hk] at hd
    rw [prod_insert hk]
    have h1 := (lines k).times (∏ j ∈ s, z i j) (by
      have h := (totalDegree_mul (1-z i k) P).trans (Nat.add_le_add_right ((totalDegree_sub ..).trans
        (max_le (by simp : (1:A).totalDegree ≤ 1) (lin i k))) _)
      have := prod_bound s (lin i)
      omega)
    convert h1.add (ih (by omega)) using 1;ring

include boole in
theorem kill_row (s : Finset J) (f : J → T) (hd : L+t ≤ D) {i : J} (hi : i ∈ s) :
    Derives F false D ((∏ k, z i k) * miss z s f) := by
  have main := (boole i (f i)).times ((∏ k ∈ univ.erase (f i), z i k) * miss z (s.erase i) f) (by
    have e := (totalDegree_sub ..).trans (max_le (show (z i (f i)^2).totalDegree ≤ 2 by
      rw [deg_square]; have := lin i (f i); omega) ((lin i (f i)).trans (by decide)))
    have u := (totalDegree_mul ..).trans (Nat.add_le_add
      (prod_bound (univ.erase (f i)) (lin i)) (miss_degree z lin (s.erase i) f))
    have jp := card_pos.mpr ⟨i,hi⟩
    have tp := card_pos.mpr ⟨f i,mem_univ _⟩
    rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ _),card_univ] at u
    rw [card_univ] at tp
    have := card_le_univ s
    omega)
  convert (Derives.zero (F := F) (D := D) (r := false)).sub main using 1
  unfold miss
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase univ (z i) (mem_univ (f i))]
  ring


include boole in
theorem short_products [CharZero K] (hd : L+t ≤ D)
    (h : Derives F false D ((∑ i, ∏ k, z i k) + 1))
    (s : Finset J) (f : J → T) : Derives F false D (miss z s f) := by
  generalize he : L-s.card = n
  induction n using Nat.strong_induction_on generalizing s f with
  | h n ih =>
    have dm := miss_degree z lin s f
    have ds := card_le_univ s
    have h1 := h.times (miss z s f) (by
      have e : (∑ i, ∏ k, z i k).totalDegree ≤ t :=
        totalDegree_finsetSum_le fun i _ => prod_bound univ (lin i)
      apply (Nat.add_le_add_right (totalDegree_add ..) _).trans
      rw [totalDegree_one]
      omega)
    have h2 : ∀ i ∈ (univ : Finset J), Derives F false D
        ((if i ∉ s then miss z s f else 0) - (∏ k, z i k)*miss z s f) := by
      intro i _
      by_cases hi : i ∈ s
      · rw [ite_eq_right (not_not.mpr hi)]
        exact Derives.zero.sub (kill_row z lin boole s f hd hi)
      rw [ite_eq_left hi]
      have hp := product_line z lin i (miss z s f) univ
        (by rw [card_univ];omega) (F := F) (D := D) (by
          intro k
          have hm := ih (L-(insert i s).card)
            (by have := card_le_univ (insert i s); rw [card_insert_of_notMem hi] at this ⊢; omega)
            (insert i s) (Function.update f i k) rfl
          rw [miss,prod_insert hi,Function.update_self] at hm
          convert hm using 2
          exact prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])
      rwa [sub_mul,one_mul] at hp
    have h3 := Derives.sum univ _ h2
    rw [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,← sum_mul] at h3
    let m := (univ.filter (fun i : J => i ∉ s)).card
    apply cancel_c (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m+1:ℕ):K) ≠ 0)
    convert h1.add h3 using 1
    rw [map_natCast,Nat.cast_succ]; unfold m; ring

end RadicalPC.Substitution
