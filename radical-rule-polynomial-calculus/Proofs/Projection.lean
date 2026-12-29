module
public import Proofs.Partition

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
open MvPolynomial
variable {M : Type} [DecidableEq M] [Fintype M] {D : ℕ}
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ

variable (p : M → Pair J T K)

def valAt (s : Finset (M × J × T)) (I : Finset M) (i : M) :=
  if i ∈ I then (p i).hi (slice s i) else (p i).lo (slice s i)

def moment (s : Finset (M × J × T)) : Vec M K :=
  fun I => ∏ i, valAt p s I i

def others (s : Finset (M × J × T)) (I : Finset M) (i : M) :=
  ∏ j ∈ univ.erase i, valAt p s I j

theorem separate (s : Finset (M × J × T)) (I : Finset M) (i : M) :
    moment p s I = valAt p s I i * others p s I i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem rest_eq {q : M → Pair J T K} {s a : Finset (M × J × T)} {I H : Finset M} {i : M}
    (h : ∀ j, j ≠ i → q j = p j ∧ slice a j = slice s j ∧ (j ∈ H ↔ j ∈ I)) :
    others q a H i = others p s I i := by
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨eq,e,m⟩ := h j (mem_erase.mp hj).1
  simp only [valAt,eq,e,m]

theorem shift_eval (s : Finset (M × J × T)) (I : Finset M) (i : M) :
    shift i (moment p s) I = (if i ∈ I then (p i).lo (slice s i) else 0) * others p s I i := by
  unfold shift
  split
  · rw [separate _ _ _ i,rest_eq p (s := s) (I := I) (i := i)
      (fun j hj => ⟨rfl,rfl,by simp [hj]⟩)]
    simp [valAt]
  · simp

def proj : R →ₗ[K] Vec M K :=
  (basisMonomials _ K).constr K fun e => moment p e.support

theorem proj_mono (e : Expn) (c : K) :
    proj p (monomial e c) = c • moment p e.support := by
  have eq : monomial e c = c • (basisMonomials _ K) e := by
    rw [coe_basisMonomials,smul_monomial,smul_eq_mul,mul_one]
  rw [eq,map_smul,proj,Module.Basis.constr_basis]

theorem proj_zero_mono : proj p 1 = moment p ∅ := by
  simpa using proj_mono p 0 1

theorem proj_one (ht : 0 < t) (h : ∀ i, Valid D 0 (p i)) :
    proj p 1 = (∏ i, (p i).lo ∅) • base M K := by
  rw [proj_zero_mono]
  funext I
  by_cases e : I = ∅
  · simp [moment,valAt,e,base]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
  rw [separate _ _ _ i]
  simp [valAt,hi,(h i).upper ∅ (by simpa),base,e]

theorem proj_bool (x : M × J × T) : proj p (X x^2-X x) = 0 := by
  rw [sq,map_sub]
  change proj p (monomial _ (1 : K) * monomial _ 1) - proj p (monomial _ 1) = 0
  rw [monomial_mul_monomial,proj_mono,proj_mono,support_plus,union_idempotent,mul_one,sub_self]

theorem proj_apply (P : R) :
    proj p P = ∑ e ∈ P.support, P.coeff e • moment p e.support := by
  calc
    _ = proj p (∑ e ∈ P.support, monomial e (P.coeff e)) := congrArg _ P.as_sum
    _ = _ := by simp only [map_sum,proj_mono]

end RadicalPC
