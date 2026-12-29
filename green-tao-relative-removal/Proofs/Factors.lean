module
public import Proofs.RealAverage
public import Proofs.Dense
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]

variable {S : Finset J} {a b : (J → X) → ℝ}
def Away (S : Finset J) (a : (J → X) → ℝ) :=
  ∀ x y, (∀ j ∈ S, x j = y j) → a x = a y
def Bdd (a : (J → X) → ℝ) := ∀ x, |a x| ≤ 1

def Factors (S : Finset J) (a : (J → X) → ℝ) :=
  ∃ g : Family J X, (∀ j, Face j (g j)) ∧ (∀ j, Bdd (g j)) ∧
    (∀ j ∉ S, g j = fun _ => 1) ∧ ∀ x, ∏ j, g j x = a x

def Light (a : (J → X) → ℝ) := ∀ i, Factors (univ.erase i) a

attribute [local instance] SimplexRemoval.realCharZero in
def observe (m : Family J X) (a : (J → X) → ℝ) := 𝔼 x, (∏ j, m j x) * a x

omit [Fintype X] [Nonempty X]
omit [Fintype J] in theorem Away.face (h : Away S a) {j : J} (hj : j ∉ S) : Face j a := by
  intro x z
  exact h _ _ fun k hk => update_of_ne (show k ≠ j by rintro rfl; contradiction) _ _

omit [Fintype J] [DecidableEq J] in
theorem Bdd.mul (h : Bdd a) (k : Bdd b) : Bdd (fun x => a x * b x) := by
  intro x; rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (h x) (k x) (abs_nonneg _) zero_le_one

omit [Fintype J] [DecidableEq J] in
theorem bit_bdd (h : Bit a) : Bdd a := by
  intro x
  rcases h x with e|e <;> simp [e]

theorem factor_one : Factors (X:=X) S (fun _ => 1) :=
  ⟨fun _ _ => 1,fun _ _ _ => rfl,fun _ _ => by simp,fun _ _ => rfl,fun _ => by simp⟩

theorem factor (h : Bdd a) {j : J} (hj : j ∈ S) (e : Face j a) : Factors S a := by
  let g : Family J X := fun k => if k = j then a else fun _ => 1
  refine ⟨g,fun k => ?_,fun k => ?_,fun k hk => ?_,fun x => ?_⟩
  · by_cases ne : k = j
    · subst k; simpa [g] using e
    simp [g,ne,Face]
  · unfold g; split
    · exact h
    exact fun _ => by simp
  · simp [g,show k ≠ j by rintro rfl; contradiction]
  simp [g,ite_apply]

theorem Factors.mul (h : Factors S a) (k : Factors S b) : Factors S (fun x => a x * b x) := by
  obtain ⟨f,r,t,p,u⟩ := h
  obtain ⟨g,s,y,q,v⟩ := k
  exact ⟨fun j x => f j x * g j x,fun j x z => by dsimp; rw [r j x z,s j x z],
    fun j => (t j).mul (y j),fun j hj => by simp [p j hj,q j hj],
    fun x => by rw [prod_mul_distrib,u,v]⟩

theorem Light.mul (h : Light a) (k : Light b) : Light (fun x => a x * b x) :=
  fun i => (h i).mul (k i)

theorem low (h : Away S a) (k : Bdd a) (p : S.card + 1 < Fintype.card J) : Light a := by
  intro i
  have t : ¬ univ.erase i ⊆ S := by
    intro w
    have e := card_le_card w
    rw [card_erase_of_mem (mem_univ _),card_univ] at e
    omega
  obtain ⟨j,hj,b⟩ := not_subset.mp t
  exact factor k hj (h.face b)

end SimplexRemoval.Box
