module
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

end RadicalPC
