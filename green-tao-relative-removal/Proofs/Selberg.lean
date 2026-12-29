module
public import Proofs.Discrepancy
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N] {a : T → V → ℤ}

def raw (P : Finset ℕ) (R n : ℕ) :=
  ∑ A ∈ D P R, ∏ p ∈ P, elem p A (n:ZMod p)

def weight (P : Finset ℕ) (R W b : ℕ) (x : ZMod N) :=
  raw P R (W*x.val+b)^2 / height P R

omit [NeZero N] in
theorem weight_nn (h : PrimeSet P) (r : 0 < R) (W b : ℕ) (x : ZMod N) :
    0 ≤ weight P R W b x := div_nonneg (sq_nonneg _) (zero_le_one.trans (height_one h r))

theorem prime_raw {n : ℕ} (h : PrimeSet P) (r : ∀ p ∈ P, p ≤ R) (q : Nat.Prime n) (l : R < n) :
    raw P R n = height P R := by
  refine sum_congr rfl fun A ha => ?_
  have s := (memD.mp ha).1
  symm
  refine prod_congr rfl (g:=fun p => elem p A (n:ZMod p)) ?_ |>.trans (prod_subset s ?_)
  · intro p hp
    have d : (n:ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq (h _ (s hp)) q]
      exact ((r p (s hp)).trans_lt l).ne
    simp [elem,center,hp,d]
  intro p _ hp
  simp [elem,hp]

omit [NeZero N] in
theorem prime_weight (h : PrimeSet P) (r : ∀ p ∈ P, p ≤ R) (u : 0 < R)
    {b : ℕ} {x : ZMod N} (q : Nat.Prime (W*x.val+b)) (l : R < W*x.val+b) :
    weight P R W b x = height P R := by
  rw [weight,prime_raw h r q l,pow_two,mul_div_cancel_right₀ _ (zero_lt_one.trans_le (height_one h u)).ne']

theorem raw_square (P : Finset ℕ) (R n : ℕ) :
    raw P R n ^ 2 = ∑ z ∈ pairs P R, ∏ p ∈ P, term p z (n:ZMod p) := by
  simp only [raw,pow_two,sum_mul_sum,pairs,sum_product,term,prod_mul_distrib]

variable [DecidableEq T]
omit [DecidableEq V] [NeZero N] in
theorem product_weight (P : Finset ℕ) (R W b : ℕ) (x : V → ZMod N) :
    ∏ i, weight P R W b (lin (a i) x) =
      (∑ z ∈ tuples T P R, actual P z (offset a W b x)) / height P R ^ Fintype.card T := by
  simp only [weight,raw_square,prod_div_distrib,prod_const,card_univ]
  rw [prod_univ_sum]
  exact congrArg (· / _) (sum_congr rfl fun z _ => prod_comm)

theorem discrepancy (h : PrimeSet P) (r : 0 < R) (u : ∀ i, ∃ v, IsUnit ((a i v):ZMod N))
    (free : ∀ p ∈ P, FreeRows a p W) (b : ℕ) :
    |(𝔼 x : V → ZMod N, ∏ i, weight P R W b (lin (a i) x)) - 1| ≤
      constant a * (R:ℝ)^(4*Fintype.card T)/N +
        ((∏ p ∈ P, (1 + loss p * 4^Fintype.card T))-1) := by
  let d := height P R ^ Fintype.card T
  have hd : 1 ≤ d := one_le_pow₀ (height_one h r)
  have pd := zero_lt_one.trans_le hd
  let C := constant a * (R:ℝ)^(4*Fintype.card T)/N
  let L := (∏ p ∈ P, (1 + loss p * 4^Fintype.card T))-1
  let V' (x : V → ZMod N) := ∑ z ∈ tuples T P R, ∏ p ∈ P, kernel a W (offset a W b x) p z
  have v (x : V → ZMod N) : |V' x - d| ≤ L*d :=
    global_error h _ (fun p hp => kernel_error (h p hp) (free p hp) _)
  have j := (abs_expect _).trans (expect_le_expect (s:=univ) (fun x _ => v x))
  rw [expect_sub_distrib,expect_const univ_nonempty,expect_const univ_nonempty] at j
  have n : 0 ≤ constant a := sum_nonneg fun _ _ => by positivity
  have c : 0 ≤ C := by unfold C; positivity
  have t := (abs_sub_le _ (𝔼 x, V' x) d).trans (add_le_add (aggregate (R:=R) h u W b) j)
  simp only [product_weight,div_eq_mul_inv,← expect_mul]
  change |(𝔼 x : V → ZMod N, ∑ z ∈ tuples T P R, actual P z (offset a W b x)) * d⁻¹ - 1| ≤
    C + L
  rw [← div_eq_mul_inv,div_sub_one pd.ne',abs_div,abs_of_pos pd,div_le_iff₀ pd,add_mul]
  exact t.trans (add_le_add_left (le_mul_of_one_le_right c hd) _)

end SimplexRemoval.Sieve
