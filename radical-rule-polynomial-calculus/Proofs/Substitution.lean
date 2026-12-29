module
public import Proofs.Projection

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

def blockSum (K J T : Type) [Field K] [Fintype J] [Fintype T] (i : M) :
    MvPolynomial (M × J × T) K := ∑ j : J, monomial (rowExp T i j) 1

omit [Fintype M] in
theorem block_bound (i : M) : (blockSum K J T i).totalDegree ≤ t := by
  apply totalDegree_finsetSum_le
  intro j _
  rw [totalDegree_monomial _ one_ne_zero,row_degree]

def move (i : M) : Vec M K →ₗ[K] Vec M K where
  toFun := shift i
  map_add' v w := by ext; simp [shift]; split <;> simp
  map_smul' c v := by ext; simp [shift]

theorem row_moment (h : ∀ i, Valid D 0 (p i)) (i : M) (e : Expn)
    (hd : e.sum (fun _ n => n) + t ≤ D) :
    (∑ j, moment p (e+rowExp T i j).support) = shift i (moment p e.support) := by
  funext I
  rw [sum_apply,shift_eval]
  have atj (j : J) : moment p (e+rowExp T i j).support I =
      (if i ∈ I then (p i).hi (slice e.support i ∪ row T j)
       else (p i).lo (slice e.support i ∪ row T j)) * others p e.support I i := by
    rw [separate _ _ _ i,rest_eq p (s := e.support) (I := I) (i := i)
      (fun m hm => ⟨rfl,slice_row_ne _ hm _,Iff.rfl⟩)]
    simp only [valAt,slice_row]
  simp only [atj,← Finset.sum_mul]
  congr 1
  have he := (Nat.add_le_add_right (slice_bound e i) t).trans hd
  by_cases hi : i ∈ I
  · simp only [hi,ite_true]; exact (h i).lift _ he
  · simp only [hi,ite_false]; exact (h i).annihilate _ he

theorem proj_block (h : ∀ i, Valid D 0 (p i)) (i : M) (P : R)
    (hd : P.totalDegree + t ≤ D) :
    proj p (P * blockSum K J T i) = shift i (proj p P) := by
  change _ = move i (proj p P)
  rw [proj_apply p P]
  conv_lhs => rw [P.as_sum]
  rw [sum_mul,map_sum,map_sum]
  apply sum_congr rfl
  intro e he
  simp only [blockSum,Finset.mul_sum,map_sum,monomial_mul_monomial,mul_one,proj_mono,← Finset.smul_sum,
    row_moment p h i e ((Nat.add_le_add_right (le_totalDegree he) t).trans hd),map_smul]
  rfl

theorem proj_block_one (h : ∀ i, Valid D 0 (p i)) (i : M) (hd : t ≤ D) :
    proj p (blockSum K J T i) = shift i (proj p 1) := by
  simpa only [one_mul] using proj_block p h i 1 (by simpa)

theorem proj_square (h : ∀ i, Valid D 0 (p i)) (i : M) (hd : 2*t ≤ D) :
    proj p ((blockSum K J T i)^2) = 0 := by
  rw [sq,proj_block p h i _ (by have he := block_bound (K := K) (J := J) (T := T) i; omega),
    proj_block_one p h i (by omega),shift_twice]

theorem proj_relation (h : ∀ i, Valid D 0 (p i)) (hd : t ≤ D) :
    proj p ((∑ i : M, blockSum K J T i)-1) = up (proj p 1) - proj p 1 := by
  simp only [map_sub,map_sum,fun i => proj_block_one p h i hd,sum_shift]

end RadicalPC
