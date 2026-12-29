module
public import Proofs.Freeze
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}

variable {S : Finset J} {a b : ∀ n, (J → X n) → ℝ} {c : ℝ}

theorem perturb {x y : ℕ → ℝ} (t : Tendsto (fun n => x n - y n) F (𝓝 0))
    (p : 0 < c) (h : ∀ᶠ n in F, c ≤ |x n|) : ∀ᶠ n in F, c/2 ≤ |y n| := by
  filter_upwards [h,t.eventually (gt_mem_nhds (by linarith : 0 < c/2)),
    t.eventually (lt_mem_nhds (by linarith : -(c/2) < 0))] with n a b d
  rcases le_abs.mp a with u|u <;> exact le_abs.mpr (by first | left; linarith | right; linarith)

theorem low_inverse (l : LinearForms F m) (p : 0 < c)
    (small : S.card + 1 < Fintype.card J) (e : ∀ n, Away S (a n)) (k : ∀ n, Bdd (a n))
    (r : ∀ n, Rect S (b n)) (y : ∀ n, Light (b n))
    (h : ∀ᶠ n in F, c ≤ |observe (m n) (fun x => a n x * b n x)|) :
    ∃ v : ∀ n, (J → X n) → ℝ, (∀ n, Lower S (v n)) ∧
      ∀ᶠ n in F, c/2/2 ≤ |observe (m n) (fun x => a n x * v n x)| := by
  have t := unweight l (fun n => (low (e n) (k n) small).mul (y n))
  have g := perturb t p h
  choose v u q using fun n => freeze (r n) (e n)
  have z := unweight l (fun n => low (S:=S) (a:=fun x => a n x * v n x)
    (fun x y h => by dsimp; rw [e n x y h,lower_away (u n) x y h])
    ((k n).mul (bit_bdd (lower_bit (u n)))) small)
  refine ⟨v,u,perturb ?_ (by positivity) (g.mono fun n hn => hn.trans (q n))⟩
  simpa only [neg_sub,neg_zero] using z.neg

omit [∀ n, Nonempty (X n)] in
theorem combine (l : LinearForms F m) (e : ∀ n, Away (univ.erase i) (a n))
    (k : ∀ n, Bdd (a n)) (r : ∀ n, Rect (univ.erase i) (b n)) :
    ∃ f : ∀ n, Family J (X n), Dominated m f ∧ (∀ n x, f n i x = m n i x * a n x) ∧
      ∀ n, density (f n) = observe (m n) (fun x => a n x * b n x) := by
  unfold Rect at r
  choose g s t z using r
  let u (n) := update (g n) i (a n)
  have h (n j) : Face j (u n j) ∧ Bdd (u n j) := by
    by_cases q : j = i
    · subst j; simp only [u,update_self]; exact ⟨(e n).face (by simp),k n⟩
    simp only [u,update_of_ne q]
    exact ⟨s _ _,bit_bdd (t _ _)⟩
  refine ⟨fun n j x => m n j x * u n j x,⟨?_,?_⟩,?_,?_⟩
  · intro n j x w; dsimp; rw [l.face n j x w,(h n j).1 x w]
  · intro n j x
    dsimp; rw [abs_mul,abs_of_nonneg (l.nn n j x)]
    exact mul_le_of_le_one_right (l.nn _ _ _) ((h n j).2 x)
  · simp [u]
  intro n
  apply expect_congr rfl
  intro x _
  dsimp; rw [prod_mul_distrib,← mul_prod_erase _ (fun j => u n j x) (mem_univ i),
    ← z n x,show u n i = a n from update_self _ _ _]
  congr 2
  exact prod_congr rfl fun j hj => by simp [u,(mem_erase.mp hj).1]
end SimplexRemoval.Box
