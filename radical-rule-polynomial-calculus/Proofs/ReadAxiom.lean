module
public import Proofs.ReadVariable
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
variable {M : Type} [DecidableEq M] [Fintype M]
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ
local notation "Y" => MvPolynomial M K
local notation "Family₁" => M → ℕ → Vec (J × T) K
variable (a : M → K) (D : ℕ) (p : M → ℕ → Vec (J × T) K)
open Function

def withBool (J T : Type) [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
    (a : M → K) (F : Set Y) :=
  substBlocks J T a '' F ∪ Set.range (fun x => X x ^ 2 - X x : M × J × T → MvPolynomial (M × J × T) K)

theorem read_subst (h : ∀ i, Good D 0 (p i)) (ht : 0 < t)
    (P : Y) (hd : P.totalDegree*t ≤ D) :
    project a D p (substBlocks J T a P) = (∏ i, p i 0 ∅) • P := by
  induction P using MvPolynomial.induction_on'' with
  | C c =>
    rw [show substBlocks J T a (C c) = C c from (substBlocks J T a).commutes c,
      project_scalar a D p h ht,← C_mul',← map_mul,mul_comm]
  | monomial_add u b P hu hb ih im =>
    have e := (Nat.mul_le_mul_right t (split_degree hu hb)).trans hd
    rw [map_add,map_add,im ((Nat.mul_le_mul_right t (le_max_left _ _)).trans e),
      ih ((Nat.mul_le_mul_right t (le_max_right _ _)).trans e),smul_add]
  | mul_X P i ih =>
    by_cases hz : P = 0
    · simp [hz]
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero i),totalDegree_X,Nat.succ_mul] at hd
    have hu := (Nat.add_le_add_right (subst_le (J := J) (T := T) a P) _).trans hd
    rw [map_mul,subst_X,mul_add,map_add,project_step a D p h ht _ i hu,
      mul_comm _ (C (a i)),C_mul',map_smul,ih (by omega),← C_mul',
      ← smul_mul_assoc]
    ring

variable {F : Set (MvPolynomial M K)}
omit [Fintype M] in
theorem forward (ht : 0 < t) (P : Y) (h : Derives F false (D/t) P) :
    Derives (withBool J T a F) false D (substBlocks J T a P) := by
  induction h with
  | input hf hd => exact .input (.inl ⟨_,hf,rfl⟩) ((subst_le ..).trans ((Nat.le_div_iff_mul_le ht).mp hd))
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add]; exact h.add g
  | scale c _ h => rw [map_smul];exact h.scale _
  | root h => cases h
  | @var P i _ hd h =>
    by_cases hz : P = 0
    · rw [hz,zero_mul,map_zero]; exact .zero
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero i),totalDegree_X,Nat.le_div_iff_mul_le ht,
      Nat.succ_mul] at hd
    rw [map_mul]
    refine h.times _ ((Nat.add_le_add (subst_le ..) ?_).trans hd)
    rw [subst_X]
    exact (totalDegree_add ..).trans (max_le (by simp) (block_bound _))

end RadicalPC.Substitution
