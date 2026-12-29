module
public import Proofs.ReadBudget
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

theorem sample_insert (ht : 0 < t) (i : M) (x : J × T) (e : Expn)
    (u v : Seq₁) (hv : Good D (t-1) v) (hd : (slice e.support i).card < D)
    (he : ∀ I : Finset (J × T), I.card < D →
        p i 0 (insert x I) = u 0 I ∧
        ∀ k, p i (k+1) (insert x I) = u (k+1) I + v k I) :
    sample a D p (e+Finsupp.single (i,x) 1).support =
      sample a D (update p i u) e.support + sample a D (update p i v) e.support * (X i-C (a i)) := by
  rw [at_i a D p _ i,at_i a D (update p i u) _ i,at_i a D (update p i v) _ i]
  rw [away a D p (s := e.support) (i := i) (fun m hm => ⟨rfl,slice_single_ne _ hm _⟩),
    away a D p (q := update p i u) (s := e.support) (i := i)
      (fun m hm => ⟨update_of_ne hm _ _,rfl⟩),
    away a D p (q := update p i v) (s := e.support) (i := i)
      (fun m hm => ⟨update_of_ne hm _ _,rfl⟩)]
  rw [update_self,update_self,slice_single,read_split _ ht hv hd (he _ hd),add_mul,mul_right_comm]

theorem project_insert (room : Enough K J T D) (h : ∀ i, Good D 0 (p i))
    (i : M) (x : J × T) (P : R) (hd : P.totalDegree < D) :
    ∃ f g : Family₁, (∀ j, Good D 0 (f j)) ∧ (∀ j, Good D 0 (g j)) ∧
      Good D (t-1) (g i) ∧ project a D p (P * X (i,x)) =
        project a D f P + project a D g P * (X i-C (a i)) := by
  obtain ⟨u,v,hu,hv,he⟩ := split_tower room (h i) x
  have hh (q : Seq₁) (hq : Good D 0 q) (m : M) : Good D 0 (update p i q m) := by
    by_cases hm : m = i
    · simpa [hm]
    · rw [update_of_ne hm]; exact h m
  have hw : Good D 0 v := ⟨fun k I hi => hv.weight k I (by omega),hv.ann,hv.next⟩
  refine ⟨update p i u,update p i v,hh u hu,hh v hw,by simpa,?_⟩
  rw [project_sum a D (update p i u),project_sum a D (update p i v),sum_mul,← sum_add_distrib]
  conv_lhs => rw [P.as_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro e hmem
  have he' := ((slice_bound e i).trans (le_totalDegree hmem)).trans_lt hd
  rw [show (X (i,x) : R) = monomial (Finsupp.single (i,x) 1) 1 from rfl,monomial_mul_monomial,
    mul_one,project_mono,sample_insert a D p room.pos i x e u v hv he' he,smul_add,smul_mul_assoc]

end RadicalPC.Substitution
