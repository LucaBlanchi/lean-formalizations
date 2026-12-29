module
public import Proofs.Shift
public import Proofs.Tail
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N] {a : T → V → ℤ}

variable [DecidableEq T]

theorem term_discrepancy (h : PrimeSet P) (u : ∀ i, ∃ v, IsUnit ((a i v):ZMod N))
    {z : T → Two} (t : z ∈ tuples T P R) (W b : ℕ) :
    |(𝔼 x : V → ZMod N, actual P z (offset a W b x)) -
      (𝔼 x : V → ZMod N, ∏ p ∈ P, kernel a W (offset a W b x) p z)| ≤
        constant a * (R:ℝ)^(2*Fintype.card T) / N := by
  let : ∀ p : P, Fact p.val.Prime := fun p => ⟨h _ p.property⟩
  let Q := R^(2*Fintype.card T)
  let f (x : V → ZMod N) := actual P z (offset a W b x)
  let g (x : V → ZMod N) (y : Sample P V) := simulated a W (offset a W b x) z y
  have v (y : Sample P V) :
      |(𝔼 x, f x) - 𝔼 x, g x y| ≤ constant a * Q / N := by
    obtain ⟨s,w⟩ := modbound h t
    obtain ⟨r,p,e⟩ := realize h s y
    have eq : (𝔼 x, f x) = 𝔼 x, f (x + fun j => (r j : ZMod N)) :=
      (Fintype.expect_equiv (Equiv.addRight (fun j => (r j : ZMod N))) _ f (fun x => rfl)).symm
    rw [eq,← expect_sub_distrib]
    refine (abs_expect _).trans ((expect_le_expect ?_).trans (boundary_avg u Q))
    intro x _
    exact shift_diff h z W b y (fun i => (p i).le.trans w) e x
  have eq (x : V → ZMod N) :
      ∏ p ∈ P, kernel a W (offset a W b x) p z = 𝔼 y, g x y :=
    (simulate_mean _ _ _ _).symm
  simp only [eq]
  rw [expect_comm (κ:=Sample P V)]
  have l := expect_le_expect (s:=univ) (fun y _ => v y)
  rw [expect_const univ_nonempty] at l
  have k := (abs_expect _).trans l
  rw [expect_sub_distrib,expect_const univ_nonempty] at k
  simpa only [Q,Nat.cast_pow] using k

theorem card_terms (h : PrimeSet P) : (tuples T P R).card ≤ R^(2*Fintype.card T) := by
  rw [tuples,Fintype.card_piFinset,prod_const,card_univ,pairs,card_product,pow_mul,pow_two]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Dsize h _) (Dsize h _)) _

theorem aggregate (h : PrimeSet P) (u : ∀ i, ∃ v, IsUnit ((a i v):ZMod N)) (W b : ℕ) :
    |(𝔼 x : V → ZMod N, ∑ z ∈ tuples T P R, actual P z (offset a W b x)) -
      (𝔼 x : V → ZMod N, ∑ z ∈ tuples T P R, ∏ p ∈ P, kernel a W (offset a W b x) p z)| ≤
      constant a * (R:ℝ)^(4*Fintype.card T)/N := by
  rw [expect_sum_comm,expect_sum_comm,← sum_sub_distrib]
  have k := sum_le_sum (fun z hz => term_discrepancy h u (z:=z) (R:=R) hz W b)
  rw [sum_const,nsmul_eq_mul] at k
  have c : 0 ≤ constant a := sum_nonneg fun _ _ => by positivity
  have r : ((tuples T P R).card:ℝ) ≤ (R:ℝ)^(2*Fintype.card T) := by exact_mod_cast card_terms h
  refine (abs_sum_le_sum_abs _ _).trans (k.trans ((mul_le_mul_of_nonneg_right r (by positivity)).trans_eq ?_))
  rw [show 4*Fintype.card T = 2*Fintype.card T + 2*Fintype.card T by omega,pow_add]
  ring

end SimplexRemoval.Sieve
