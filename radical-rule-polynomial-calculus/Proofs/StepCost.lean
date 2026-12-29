module
public import Proofs.Exact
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
variable {P Q : MvPolynomial σ K}
local notation "A" => MvPolynomial σ K

/-- Ordinary derivations between successive radical conclusions in proof order.
An earlier conclusion can be re-used without incurring another radical step. -/
inductive Steps (D : ℕ) : Set A → List A → Prop where
  | finish {G : Set A} : Derives G false D 1 → Steps D G []
  | take {G : Set A} {P : A} {rest : List A} :
      Derives G false D (P ^ 2) → Steps D (insert P G) rest → Steps D G (P :: rest)

theorem weight {B : ℕ} (sq : Derives F false B (P ^ 2)) (h : Derives (insert P F) false B Q) :
    Derives F false (B + P.totalDegree) (Q*P) := by
  induction h with
  | @input R hf hd =>
    rcases hf with rfl|hf
    · rw [← pow_two]; exact monotone sq (by omega)
    exact (Derives.input hf (hd.trans (show B ≤ B + P.totalDegree by omega))).times _
      (Nat.add_le_add_right hd _)
  | zero => rw [zero_mul]; exact .zero
  | add _ _ u v => rw [add_mul]; exact u.add v
  | scale c _ u => rw [smul_mul_assoc]; exact u.scale _
  | root he => cases he
  | @var R i _ hd ih =>
    rw [mul_right_comm]
    apply ih.var
    rw [mul_right_comm]
    exact (totalDegree_mul ..).trans (Nat.add_le_add_right hd _)

theorem replay {B : ℕ} (hb : D ≤ B) (hp : Derives F false B P)
    (h : Derives (insert P F) false D Q) : Derives F false B Q := by
  induction h with
  | input hf hd =>
    rcases hf with rfl|hf
    · exact hp
    exact .input hf (hd.trans hb)
  | zero => exact .zero
  | add _ _ u v => exact u.add v
  | scale c _ u => exact u.scale _
  | root he => cases he
  | var i _ hd ih => exact ih.var i (hd.trans hb)

theorem cost {l : List A} (h : Steps D F l) :
    Derives F false (D+(l.map totalDegree).sum) 1 ∧
      (l.map totalDegree).sum ≤ l.length * (D/2) := by
  induction h with
  | finish h => simpa
  | @take G P rest sq _ ih =>
    have h := weight (monotone sq (by exact Nat.le_add_right _ _)) ih.1
    rw [one_mul] at h
    have d := sq.degree
    rw [deg_square] at d
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact ⟨replay (by omega) (monotone h (by omega)) ih.1,by omega⟩

theorem step_bound [CharZero K] (m l : ℕ) (hm : 3 ≤ m) (hl : 2*((m+1)/2)-1 ≤ l)
    (ps : List (MvPolynomial (Fin m × Fin l × Unit) K))
    (h : Steps D (family K (Fin m) (Fin l) Unit) ps) :
    (m+1)/2+1 ≤ D + ps.length * (D/2) :=
  ((RadicalPC.exact_degree K m l hm hl _).1.mp (cost h).1).trans (Nat.add_le_add_left (cost h).2 D)

end RadicalPC.Substitution
