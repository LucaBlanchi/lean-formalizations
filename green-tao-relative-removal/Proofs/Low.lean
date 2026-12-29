module
public import Proofs.Factors
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}


theorem drop (l : LinearForms F m) (i : J) {a : ∀ n, (J → X n) → ℝ}
    (h : ∀ n, Factors (univ.erase i) (a n)) :
    Tendsto (fun n => observe (m n) (a n) -
      observe (update (m n) i (fun _ => 1)) (a n)) F (𝓝 0) := by
  unfold Factors at h
  choose g e b s z using h
  let f (n) : Family J (X n) := fun j x =>
    if j = i then m n i x - 1 else m n j x * g n j x
  have t : Tendsto (fun n => val base (f n)) F (𝓝 0) := by
    refine strong l base_valid (i:=i) (by simp [base]) (fun n x => by simp [f]) ?_ ?_
      (univ.erase i) (by simp) (fun j _ => base_fresh j) ?_
    · intro n j ne x w
      simp only [f,ite_eq_right ne,l.face n j x w,e n j x w]
    · intro n j ne x
      simp only [f,ite_eq_right ne,abs_mul,abs_of_nonneg (l.nn n j x)]
      exact mul_le_of_le_one_right (l.nn n j x) (b n j x)
    · intro n j ne r; simp [ne] at r
  convert t using 1
  funext n
  rw [base_val,observe,observe,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  have o : (∏ j ∈ univ.erase i, f n j x) =
      (∏ j ∈ univ.erase i, m n j x) * (∏ j ∈ univ.erase i, g n j x) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j hj => by simp [f,(mem_erase.mp hj).1]
  have w := congrFun (changed (m n) (fun _ => 1) i) x
  unfold leaf at w
  rw [← z n x,← mul_prod_erase _ (fun j => g n j x) (mem_univ i),
    ← mul_prod_erase _ (fun j => f n j x) (mem_univ i),
    ← mul_prod_erase _ (fun j => m n j x) (mem_univ i),
    ← mul_prod_erase _ (fun j => update (m n) i (fun _ => 1) j x) (mem_univ i),
    update_self,s n i (by simp),w,o,show f n i x = m n i x - 1 by simp [f]]
  ring

theorem unweight (l : LinearForms F m) {a : ∀ n, (J → X n) → ℝ}
    (h : ∀ n, Light (a n)) :
    Tendsto (fun n => observe (m n) (a n) - 𝔼 x, a n x) F (𝓝 0) := by
  suffices ∀ T : Finset J, Tendsto (fun n => observe (mask m T n) (a n) - 𝔼 x, a n x)
      F (𝓝 0) by simpa only [show mask m univ = m by funext n j; simp [mask]] using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [observe,mask,tendsto_const_nhds]
  | @insert i T hi ih =>
    have e (n) : update (mask m (insert i T) n) i (fun _ => 1) = mask m T n := by
      funext j
      by_cases q : j = i <;> simp [q,mask,hi]
    have r := (drop (l.masked (insert i T)) i (fun n => h n i)).add ih
    simpa only [e,sub_add_sub_cancel,zero_add] using r
end SimplexRemoval.Box
