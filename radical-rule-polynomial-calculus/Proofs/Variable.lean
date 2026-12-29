module
public import Proofs.Cutoff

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

open Function

theorem single_moment (i : M) (x : J × T) (e : Expn) (a b : Pair J T K)
    (lo : (p i).lo (insert x (slice e.support i)) = a.lo (slice e.support i))
    (hi : (p i).hi (insert x (slice e.support i)) = a.hi (slice e.support i) + b.lo (slice e.support i)) :
    moment p (e+Finsupp.single (i,x) 1).support =
      moment (update p i a) e.support + shift i (moment (update p i b) e.support) := by
  funext I
  rw [Pi.add_apply,shift_eval,separate p _ I i,separate (update p i a) _ I i]
  rw [rest_eq p (s := e.support) (I := I) (i := i) (fun m hm => ⟨rfl,slice_single_ne _ hm _,Iff.rfl⟩),
    rest_eq p (q := update p i a) (s := e.support) (I := I) (i := i) (fun m hm => ⟨update_of_ne hm _ _,rfl,Iff.rfl⟩),
    rest_eq p (q := update p i b) (s := e.support) (I := I) (i := i) (fun m hm => ⟨update_of_ne hm _ _,rfl,Iff.rfl⟩)]
  by_cases hm : i ∈ I <;> simp [valAt,hm,lo,hi,add_mul]

theorem proj_variable (room : Room K J T D) (h : ∀ i, Valid D 0 (p i)) (i : M)
    (x : J × T) (P : R) (hd : P.totalDegree < D) :
    ∃ a b : M → Pair J T K, (∀ m, Valid D 0 (a m)) ∧ (∀ m, Valid D 0 (b m)) ∧
      Below (D/t) (proj b P) ∧ proj p (P * X (i,x)) = proj a P + shift i (proj b P) := by
  obtain ⟨a,b,ha,hb,e⟩ := split_pair room (h i) x
  have hh (c : Pair J T K) (hc : Valid D 0 c) (m : M) : Valid D 0 (update p i c m) := by
    by_cases hm : m = i
    · simpa [hm]
    · rw [update_of_ne hm]; exact h m
  refine ⟨update p i a,update p i b,hh a ha,hh b hb.weaken,proj_below _ room.pos
    (i := i) (hh b hb.weaken) (by simpa) _ hd,?_⟩
  change _ = _ + move i _
  rw [proj_apply (update p i a),proj_apply (update p i b)]
  conv_lhs => rw [P.as_sum]
  rw [sum_mul,map_sum,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  obtain ⟨lo,hi⟩ := e _ (((slice_bound u i).trans (le_totalDegree hu)).trans_lt hd)
  rw [show (X (i,x) : R) = monomial (Finsupp.single (i,x) 1) 1 from rfl,monomial_mul_monomial,
    mul_one,proj_mono,single_moment p i x u a b lo hi,smul_add,map_smul]
  rfl

end RadicalPC
