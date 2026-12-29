module
public import Proofs.ReadTower
public import Proofs.BlockDegree
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J

local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K
variable {M : Type} [DecidableEq M] [Fintype M]
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ
local notation "Y" => MvPolynomial M K
local notation "Family₁" => M → ℕ → Vec (J × T) K
variable (a : M → K) (D : ℕ) (p : M → ℕ → Vec (J × T) K)
open Function

def sample (s : Finset (M × J × T)) : Y :=
  ∏ i, read D (X i-C (a i)) (p i) (slice s i)

def apart (s : Finset (M × J × T)) (i : M) : Y :=
  ∏ m ∈ univ.erase i, read D (X m-C (a m)) (p m) (slice s m)

theorem at_i (s : Finset (M × J × T)) (i : M) :
    sample a D p s = read D (X i-C (a i)) (p i) (slice s i) * apart a D p s i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem away {q : Family₁} {s z : Finset (M × J × T)} {i : M}
    (h : ∀ j, j ≠ i → q j = p j ∧ slice z j = slice s j) :
    apart a D q z i = apart a D p s i := by
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨eq,e⟩ := h j (mem_erase.mp hj).1
  rw [eq,e]

def project : R →ₗ[K] Y :=
  (basisMonomials _ K).constr K fun e => sample a D p e.support

theorem project_mono (e : Expn) (c : K) :
    project a D p (monomial e c) = c • sample a D p e.support := by
  have eq : monomial e c = c • (basisMonomials _ K) e := by
    rw [coe_basisMonomials,smul_monomial,smul_eq_mul,mul_one]
  rw [eq,map_smul,project,Module.Basis.constr_basis]

theorem project_sum (P : R) :
    project a D p P = ∑ e ∈ P.support, P.coeff e • sample a D p e.support := by
  calc
    _ = project a D p (∑ e ∈ P.support, monomial e (P.coeff e)) := congrArg _ P.as_sum
    _ = _ := by simp only [map_sum,project_mono]

theorem project_scalar (h : ∀ i, Good D 0 (p i)) (ht : 0 < t) (c : K) :
    project a D p (C c) = C (c * ∏ i, p i 0 ∅) := by
  change project a D p (monomial 0 c) = _
  rw [project_mono,map_mul,map_prod,C_mul']
  simp [sample,read_empty _ (h _) ht]

theorem project_bool (x : M × J × T) : project a D p (X x^2-X x) = 0 := by
  rw [sq,map_sub]
  change project a D p (monomial _ (1 : K) * monomial _ 1) - project a D p (monomial _ 1) = 0
  rw [monomial_mul_monomial,project_mono,project_mono,support_plus,union_idempotent,mul_one,sub_self]

theorem sample_step (h : ∀ i, Good D 0 (p i)) (ht : 0 < t) (e : Expn) (i : M)
    (hi : e.sum (fun _ n => n)+t ≤ D) :
    ∑ j : J, sample a D p (e+rowExp T i j).support = sample a D p e.support * (X i-C (a i)) := by
  have step (j : J) : sample a D p (e+rowExp T i j).support =
      read D (X i-C (a i)) (p i) (slice e.support i ∪ row T j) * apart a D p e.support i := by
    rw [at_i a D p _ i,slice_row,away a D p (s := e.support)
      (fun m hm => ⟨rfl,slice_row_ne _ hm _⟩)]
  simp_rw [step]
  rw [← sum_mul,read_step _ (h i) ht ((Nat.add_le_add_right (slice_bound e i) _).trans hi),
    at_i a D p _ i,mul_right_comm]

theorem project_step (h : ∀ i, Good D 0 (p i)) (ht : 0 < t) (P : R) (i : M)
    (hi : P.totalDegree+t ≤ D) :
    project a D p (P*blockSum K J T i) = project a D p P * (X i-C (a i)) := by
  rw [project_sum a D p P,sum_mul]
  conv_lhs => rw [P.as_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro e he
  rw [blockSum,mul_sum,map_sum]
  simp only [monomial_mul_monomial,project_mono,mul_one]
  rw [← smul_sum,sample_step a D p h ht e i ((Nat.add_le_add_right (le_totalDegree he) _).trans hi),
    smul_mul_assoc]

end RadicalPC.Substitution
