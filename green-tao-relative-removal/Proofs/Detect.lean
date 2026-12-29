module
public import Proofs.Inverse
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}

variable {S : Finset J} {a b : ∀ n, (J → X n) → ℝ} {c : ℝ}

theorem top_inverse (l : LinearForms F m) (p : 0 < c)
    (e : ∀ n, Away (univ.erase i) (a n)) (k : ∀ n, Bdd (a n))
    (r : ∀ n, Rect (univ.erase i) (b n))
    (h : ∀ᶠ n in F, c ≤ |observe (m n) (fun x => a n x * b n x)|) :
    ∃ v : ∀ n, (J → X n) → ℝ, (∀ n, Lower (univ.erase i) (v n)) ∧
      ∀ᶠ n in F, threshold (univ.erase i).card c / 2 ≤
        |observe (m n) (fun x => a n x * v n x)| := by
  obtain ⟨f,d,s,bf⟩ := combine l e k r
  obtain ⟨g,u,t⟩ := densify l d p (by simpa only [bf] using h) (univ.erase i)
  let y (n) (x : J → X n) := ∏ j ∈ univ.erase i, g n j x
  have b (n) : Rect (univ.erase i) (y n) := by
    refine ⟨update (g n) i (fun _ => 1),?_,?_,?_⟩
    · intro j
      by_cases q : j = i
      · simp [q,Face]
      rw [update_of_ne q]; exact (u n j).1
    · intro j
      by_cases q : j = i
      · simp [q,Bit]
      rw [update_of_ne q]; exact (u n j).2.1 (by simp [q])
    exact fun x => prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  have w (n) : Away (univ.erase i) (fun x => m n i x * a n x) := by
    intro x z h
    dsimp
    have q : update x i (z i) = z := by
      funext j
      by_cases ne : j = i
      · simp [ne]
      rw [update_of_ne ne,h j (by simp [ne])]
    rw [e n x z h,← l.face n i x (z i),q]
  choose v o q using fun n => freeze (b n) (w n)
  have he (n) : density (g n) = 𝔼 x, m n i x * a n x * y n x := by
    apply expect_congr rfl
    intro x _
    rw [← mul_prod_erase _ _ (mem_univ i),(u n i).2.2 (by simp),s n x]
  have z := marginal_error l i (fun n x => a n x * v n x)
    (fun n x z => by dsimp; rw [(e n).face (j:=i) (by simp) x z,
      (lower_away (o n)).face (j:=i) (by simp) x z])
    (fun n => (k n).mul (bit_bdd (lower_bit (o n))))
  refine ⟨v,o,perturb (x:=fun n => 𝔼 x, m n i x * a n x * v n x)
    ?_ (threshold_pos p _) (t.mono fun n h => (by rw [he] at h; exact h.trans (q n)))⟩
  simpa only [neg_sub,neg_zero,mul_assoc,observe] using z.neg
end SimplexRemoval.Box
