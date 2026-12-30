module
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
public import Proofs

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial Finset
variable {σ K : Type} [Field K]

variable {F : Set (MvPolynomial σ K)} {D d n : ℕ} {P : MvPolynomial σ K}

/-- Theorem 1 in characteristic zero. No finite degree bound suffices. -/
theorem no_bound [CharZero K] (hd : 2 ≤ d) : ¬Bound K d n := by
  exact unbounded hd

/-- Theorem 1 in prime characteristic. The best bound for all finite systems. -/
theorem sharp (p : ℕ) [Fact p.Prime] [CharP K p] (hd : 2 ≤ d) :
    Bound K d n ↔ max d (p * (d/2)) ≤ n := by
  exact optimal p hd

/-- Theorem 2, both degree assertions for the stated range of block lengths. -/
theorem separation (K : Type) [Field K] [CharZero K] (m l : ℕ)
    (hm : 3 ≤ m) (hl : 2*((m+1)/2)-1 ≤ l) (d : ℕ) :
    (Derives (family K (Fin m) (Fin l) Unit) false d 1 ↔ (m+1)/2 + 1 ≤ d) ∧
    (Derives (family K (Fin m) (Fin l) Unit) true d 1 ↔ 2 ≤ d) := by
  exact exact_degree K m l hm hl d

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Section 5. Simulation applies even to derivations of nonconstant lines. -/
theorem elimination (hf : Boolean F) (h : Derives F true D P) :
    Derives F false (max D (p * (D / 2))) P := by
  exact simulate p hf h


open Substitution

/-- Theorem 4, valid also for infinite sets of input equations. -/
theorem substitution {J T M : Type} [Fintype J] [Fintype T] [Fintype M]
    [DecidableEq J] [DecidableEq T] [DecidableEq M] (a : M → K)
    (ht : 0 < Fintype.card T) (hl : Long D (Fintype.card T) (Fintype.card J))
    (hs : Safe K (D / Fintype.card T)) (G : Set (MvPolynomial M K)) (H : MvPolynomial M K)
    (hd : H.totalDegree ≤ D / Fintype.card T) :
    Derives G false (D / Fintype.card T) H ↔
      Derives (withBool J T a G) false D (substBlocks J T a H) := by
  exact transfer a D ⟨ht,hl,hs⟩ H hd

/-- Every smaller positive length fails on the equation y+1, in characteristic zero. -/
theorem threshold [CharZero K] {J T : Type} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]
    (hd : 2 ≤ D) (ht : 0 < Fintype.card T) (hl : 0 < Fintype.card J)
    (hs : ¬ Long D (Fintype.card T) (Fintype.card J)) :
    ¬ Derives ({X () + 1} : Set (MvPolynomial Unit K)) false (D / Fintype.card T) 1 ∧
    Derives (withBool J T (fun _ : Unit => (0:K)) {X () + 1}) false D 1 := by
  exact sharp_transfer hd ht hl hs

theorem square_obstruction {m : ℕ} (hm : 2*D ≤ m+1) (hd : 1 ≤ D) (hs : Safe K D) :
    ¬ Derives (squareSystem K m) false D 1 := by
  exact square_lower hm hd hs

theorem square_degree [CharZero K] (m : ℕ) (hm : 2 ≤ m) :
    Derives (squareSystem K m) false D 1 ↔ (m+1)/2+1 ≤ D := by
  exact square_exact m hm

theorem radical_cost {l : List (MvPolynomial σ K)} (h : Steps D F l) :
    Derives F false (D+(l.map totalDegree).sum) 1 ∧
      (l.map totalDegree).sum ≤ l.length * (D/2) := by
  exact cost h

theorem radical_count [CharZero K] (m l : ℕ) (hm : 3 ≤ m) (hl : 2*((m+1)/2)-1 ≤ l)
    (ps : List (MvPolynomial (Fin m × Fin l × Unit) K))
    (h : Steps D (family K (Fin m) (Fin l) Unit) ps) :
    (m+1)/2+1 ≤ D + ps.length * (D/2) := by
  exact step_bound m l hm hl ps h

/-- Theorem 2, PC size. Every ordinary list refutation has at least 2^k monomials. -/
theorem pc_size [CharZero K] {m k : ℕ} (hk : 2 ≤ k) (hm : 2*k ≤ m+1)
    {A : List (MvPolynomial (Size.Var m false) K)}
    (hl : Size.Valid (Size.inputs K m false) false A) (one : 1 ∈ A) :
    2^k ≤ Size.cost A := by
  exact Size.pc_lower hk hm hl one

/-- Theorem 2, PCR size. The bound with complements, clearing the denominator. -/
theorem pcr_size [CharZero K] {m k : ℕ} (hk : 2 ≤ k) (hm : 2*k ≤ m+1)
    {A : List (MvPolynomial (Size.Var m true) K)}
    (hl : Size.Valid (Size.inputs K m true) false A) (one : 1 ∈ A) :
    4^k ≤ Size.cost A * 3^k := by
  exact Size.size_lower hk hm hl one

/-- Theorem 2, radical size. A cubic bound for the explicit radical refutation. -/
theorem short_proof (K : Type) [Field K] {m : ℕ} (hm : 1 ≤ m) (pcr : Bool) :
    ∃ L, Size.Valid (Size.inputs K m pcr) true L ∧ (1 : MvPolynomial (Size.Var m pcr) K) ∈ L ∧
      Size.cost L ≤ 6*m^3 + 4*m^2 + 2 := by
  exact Size.radical_short hm

/-- Section 6, size simulation. Explicit multiplicative cost for eliminating n roots. -/
theorem size_simulation {L : List (MvPolynomial σ K)}
    (hf : ∀ P ∈ F, P.totalDegree ≤ D) (h : Size.Trace F L n) (one : 1 ∈ L) :
    ∃ T, Size.Valid F false T ∧ 1 ∈ T ∧
      Size.cost T ≤ Size.cost L * (4 + Size.cost L * (D + Size.cost L + Size.cost L))^n := by
  exact Size.pc_cost h one (Size.trace_degree h hf)

/-- Section 6, size versus number of radical steps. Finite inequality for odd and even block counts. -/
theorem size_tradeoff [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {A : List (MvPolynomial (Size.Var m false) K)}
    (h : Size.Trace (Size.inputs K m false) A n) (one : 1 ∈ A) :
    2^((m+1)/2) ≤ Size.cost A * (4 + Size.cost A * (2 + Size.cost A + Size.cost A))^n := by
  exact Size.size_steps hm h one

/-- Section 6, Nullstellensatz. Exact static degree on the family of Theorem 2. -/
theorem static_degree [CharZero K] (m l : ℕ) (hm : 2 ≤ m) (hl : 2*m-1 ≤ l) :
    1 ∈ staticSpace (family K (Fin m) (Fin l) Unit) D ↔ m+1 ≤ D := by
  exact ⟨fun h => Classical.byContradiction fun hd => Static.lower hm hl (by omega) h, Static.upper⟩

/-- Polynomial size forces at least a constant times m / log m radical inferences. -/
theorem logarithmic_tradeoff [CharZero K] {m a : ℕ} (hm : 2^(8*a+4) ≤ m)
    {A : List (MvPolynomial (Size.Var m false) K)}
    (h : Size.Trace (Size.inputs K m false) A n) (one : 1 ∈ A)
    (hs : Size.cost A ≤ m^a) :
    m ≤ 4 * (2*a+3) * (Nat.log 2 m + 1) * n := by
  let t := Nat.log 2 m
  have ht : 8*a+4 ≤ t := Nat.le_log_of_pow_le (by decide) hm
  have hsq (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ 2 k]; nlinarith
  have htm : t^2 ≤ m := (hsq t (by omega)).trans
    (Nat.pow_log_le_self _ (by have := Nat.two_pow_pos (8*a+4); omega))
  have hm4 : 3 ≤ m := by nlinarith
  have hx : 4 * ((t+1)*a) ≤ m := by nlinarith
  let x := (t+1)*a
  have hs' : Size.cost A ≤ 2^x := by
    unfold x
    rw [pow_mul]
    exact hs.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le _)
  have he : 4 + Size.cost A * (2 + Size.cost A + Size.cost A) ≤ 2^(3+x*2) := by
    rw [pow_add,pow_mul]
    have hp : 1 ≤ 2^x := Nat.one_le_two_pow
    nlinarith [Nat.mul_le_mul hs' hs']
  have hh := (size_tradeoff hm4 h one).trans (Nat.mul_le_mul hs' (Nat.pow_le_pow_left he n))
  rw [← pow_mul,← pow_add] at hh
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  have hu : (3+x*2)*n ≤ (2*a+3)*(t+1)*n := Nat.mul_le_mul_right _ (by unfold x; nlinarith)
  change m ≤ 4*(2*a+3)*(t+1)*n
  change 4*x ≤ m at hx
  rw [mul_assoc 4, mul_assoc 4]
  omega

end RadicalPC
