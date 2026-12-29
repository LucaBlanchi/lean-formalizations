module
public import Proofs.Weights
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}


def Dominated (m f : ∀ n, Family J (X n)) :=
  (∀ n j, Face j (f n j)) ∧ ∀ n j x, |f n j x| ≤ m n j x

theorem err (l : LinearForms F m) (b : Dominated m f) (j : J) :
    Tendsto (fun n => 𝔼 x, (m n j x - 1) * (slice (f n) j x)^2) F (𝓝 0) := by
  let g (n : ℕ) (x : J → X n) := m n j x - 1
  let u (n) := update (f n) j (g n)
  have t : Tendsto (fun n => val (step base j) (u n)) F (𝓝 0) := by
    refine strong l (valid_step base_valid j) (i:=j) (by simp [step,base])
      (fun n x => by simp [u,g]) ?_ ?_ (univ.erase j) (by simp) ?_ ?_
    · intro n i ne
      simp only [u,update_of_ne ne]; exact b.1 n i
    · intro n i ne x
      simp only [u,update_of_ne ne]
      exact b.2 n i x
    · exact fun i hi => fresh_step (mem_erase.mp hi).1 (base_fresh _)
    · intro n i ne h
      simp [ne] at h
  have e (n) : Face j (g n) := fun x z => by unfold g; rw [l.face n j x z]
  simpa only [u,fun n => second_mean (f n) (g n) (e n)] using t

theorem marginal_error (l : LinearForms F m) (i : J) (a : ∀ n, (J → X n) → ℝ)
    (e : ∀ n, Face i (a n)) (b : ∀ n x, |a n x| ≤ 1) :
    Tendsto (fun n => (𝔼 x, (∏ j, m n j x) * a n x) - 𝔼 x, m n i x * a n x) F (𝓝 0) := by
  have t := (l.mean i).mul (l.var i)
  rw [mul_zero] at t
  apply sq_zero t
  intro n
  let g (x) := m n i x * a n x
  have u : Face i g := fun x z => by unfold g; rw [e n x z,l.face n i x z]
  have h : (𝔼 x, (∏ j, m n j x) * a n x) = density (update (m n) i g) := by
    apply expect_congr rfl
    intro x _
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => update (m n) i g j x) (mem_univ i)]
    have r := congrFun (changed (m n) g i) x
    unfold leaf at r
    rw [r,update_self]; unfold g; ring
  have c (x) : |g x| ≤ m n i x := by
    unfold g
    rw [abs_mul,abs_of_nonneg (l.nn n i x)]
    exact mul_le_of_le_one_right (l.nn _ _ _) (b n x)
  rw [h,first_mean _ _ u,← expect_sub_distrib]
  simpa only [mul_sub,mul_one,g] using cauchy c (fun x => slice (m n) i x - 1)
end SimplexRemoval.Box
