module
public import Proofs.Dyadic
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]

def checkFn (B : Set (Space J X)) (n : ℕ) (x : J → X n) := hit B (point n x)

def checks (X : ℕ → Type) (S : Finset J) : Set (Set (Space J X)) :=
  {B | MeasurableSet[others (fieldOf X) S] B ∧ IsClopen B ∧
    (∀ n, Rect S (checkFn B n)) ∧ (S.card+1 < Fintype.card J → ∀ n, Light (checkFn B n))}

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
omit [Fintype J] [DecidableEq J] in
theorem check_bit (B : Set (Space J X)) (n) : Bit (checkFn B n) := by
  intro x; by_cases h : point n x ∈ B <;> simp [checkFn,hit,h]

omit [Fintype J] [DecidableEq J] in
theorem check_away {B : Set (Space J X)} (h : B ∈ cys X S) (n) :
    Away S (checkFn B n) := by
  intro x y e
  by_cases a : point n x ∈ B
  · simp [checkFn,hit,a,(h.2 n x y e).mp a]
  simp [checkFn,hit,a,mt (h.2 n x y e).mpr a]

theorem check_univ : Set.univ ∈ checks X S := by
  refine ⟨MeasurableSet.univ,isClopen_univ,fun n => ?_,fun _ n j => ?_⟩
  · exact ⟨fun _ _ => 1,fun _ _ _ => rfl,fun _ _ => Or.inr rfl,by simp [checkFn,hit]⟩
  convert factor_one (S:=Finset.univ.erase j) (X:=X n) using 1
  funext x; simp [checkFn,hit]

theorem check_pi (X : ℕ → Type) (S : Finset J) : IsPiSystem (checks X S) := by
  intro A h B k _
  have e (n) : checkFn (A ∩ B) n = fun x => checkFn A n x * checkFn B n x := by
    funext x
    by_cases a : point n x ∈ A
    · by_cases b : point n x ∈ B
      · simp [checkFn,hit,a,b,show point n x ∈ A ∩ B from ⟨a,b⟩]
      simp [checkFn,hit,b,show point n x ∉ A ∩ B from fun p => b p.2]
    simp [checkFn,hit,a,show point n x ∉ A ∩ B from fun p => a p.1]
  exact ⟨h.1.inter k.1,h.2.1.inter k.2.1,fun n => by
    rw [e]; exact (h.2.2.1 n).mul (k.2.2.1 n),fun l n => by
      rw [e]; exact (h.2.2.2 l n).mul (k.2.2.2 l n)⟩

theorem check_eq (X : ℕ → Type) (S : Finset J) :
    others (fieldOf X) S = generateFrom (checks X S) := by
  refine le_antisymm (iSup_le fun T => iSup_le fun h => generateFrom_le ?_)
    (generateFrom_le fun _ k => k.1)
  intro B b
  obtain ⟨j,hj,nj⟩ := Finset.not_subset.mp h.2
  have e : fieldOf X T ≤ others (fieldOf X) S :=
    le_iSup_of_le T (le_iSup_of_le h le_rfl)
  refine measurableSet_generateFrom ⟨e B (measurableSet_generateFrom b),b.1,fun n => ?_,
    fun k n => low (check_away b n) (bit_bdd (check_bit B n)) (by omega)⟩
  let f (i : J) : (J → X n) → ℝ := if i = j then checkFn B n else fun _ => 1
  refine ⟨f,fun i => ?_,fun i => ?_,fun x => ?_⟩
  · by_cases r : i = j
    · subst i; simp only [f,ite_true]; exact (check_away b n).face nj
    simp [f,r,Face]
  · unfold f; split
    · exact check_bit _ _
    exact fun _ => Or.inr rfl
  simp [f,ite_apply,hj]

omit [Fintype J] in
theorem lower_event {v : ∀ n, (J → X n) → ℝ} (t : ∀ n, Lower S (v n)) :
    ∃ B : Set (Space J X), MeasurableSet[lower (fieldOf X) S] B ∧ IsClopen B ∧
      ∀ n x, checkFn B n x = v n x := by
  unfold Lower at t
  choose g h r e using t
  let B (j : J) := cylinder (fun n => g n j)
  have hc (j) (hj : j ∈ S) : B j ∈ cys X (S.erase j) := cy_mem (fun n => h n j hj)
  refine ⟨⋂ j ∈ S, B j,?_,?_,?_⟩
  · refine MeasurableSet.biInter S.countable_toSet fun j hj => ?_
    have m : fieldOf X (S.erase j) ≤ lower (fieldOf X) S :=
      le_iSup_of_le _ (le_iSup_of_le (Finset.erase_ssubset hj) le_rfl)
    exact m _ (measurableSet_generateFrom (hc _ hj))
  · exact ⟨isClosed_biInter fun j hj => (hc j hj).1.1,
      isOpen_biInter_finset fun j hj => (hc j hj).1.2⟩
  intro n x
  by_cases p : ∀ j ∈ S, g n j x = 1
  · have a : point n x ∈ ⋂ j ∈ S, B j := mem_iInter₂.mpr fun j hj => (cy_point _ _ _).mpr (p j hj)
    rw [← e,Finset.prod_eq_one p]
    simp [checkFn,hit,a]
  push Not at p
  obtain ⟨j,hj,u⟩ := p
  have a : point n x ∉ ⋂ i ∈ S, B i := fun b => u ((cy_point _ _ _).mp (mem_iInter₂.mp b j hj))
  rw [← e,Finset.prod_eq_zero hj ((r n j hj x).resolve_right u)]
  simp [checkFn,hit,a]
end SimplexRemoval.Stone
