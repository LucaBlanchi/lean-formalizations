module
public import Proofs.Sign
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}


def changedAt (T : Finset J) (f g : ∀ n, Family J (X n)) : Prop :=
  ∀ n j, Face j (g n j) ∧ (j ∈ T → Bit (g n j)) ∧ (j ∉ T → g n j = f n j)

def threshold : ℕ → ℝ → ℝ
  | 0, c => c
  | k+1, c => threshold k (c^2/16)

theorem threshold_pos {c : ℝ} (p : 0 < c) (k) : 0 < threshold k c := by
  induction k generalizing c with
  | zero => exact p
  | succ k ih => exact ih (by positivity)

theorem densify (l : LinearForms F m) (b : Dominated m f)
    {c : ℝ} (p : 0 < c) (h : ∀ᶠ n in F, c ≤ |density (f n)|) (T : Finset J) :
    ∃ g : ∀ n, Family J (X n), changedAt T f g ∧
      ∀ᶠ n in F, threshold T.card c ≤ |density (g n)| := by
  induction T using Finset.induction_on generalizing f m c with
  | empty => exact ⟨f,fun n j => ⟨b.1 n j,by simp,fun _ => rfl⟩,h⟩
  | @insert j T hj ih =>
    choose v r a u using fun n => pick_bit (f n) j
    let y (n) := update (f n) j (v n)
    have d : Dominated (fun n => update (m n) j (fun _ => 1)) y := by
      constructor
      · intro n i
        by_cases q : i = j
        · subst i; simp [y,r]
        simp only [y,update_of_ne q]; exact b.1 _ _
      · intro n i x
        by_cases q : i = j
        · subst i
          rcases a n x with t|t <;> simp [y,t]
        simp only [y,update_of_ne q]; exact b.2 _ _ _
    have v0 := (err l b j).add ((l.var' j).const_mul 4)
    rw [mul_zero,add_zero] at v0
    have e : ∀ᶠ n in F, c^2/16 ≤ |density (y n)| := by
      filter_upwards [h,v0.eventually (gt_mem_nhds (by positivity : 0 < c^2/4)),
        (l.mean j).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn hv hm
      have q := lower_step (b.2 n) (b.1 n j) (u n)
      have t := pow_le_pow_left₀ p.le hn 2
      rw [sq_abs] at t
      have w : 0 ≤ 𝔼 x, m n j x := expect_nonneg fun x _ => l.nn _ _ _
      change (𝔼 x, m n j x) < 2 at hm
      unfold y
      by_contra! r'
      have s : 0 < c^2 := by positivity
      nlinarith [mul_nonneg w (sub_nonneg.mpr hv.le),
        mul_nonneg w (sub_nonneg.mpr r'.le)]
    obtain ⟨g,bg,cg⟩ := ih (l.off j) d (by positivity) e
    refine ⟨g,fun n i => ⟨(bg n i).1,?_,?_⟩,by rwa [card_insert_of_notMem hj,threshold]⟩
    · intro hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [(bg n i).2.2 hj]; simpa [y] using a n
      exact (bg n i).2.1 hi
    · intro hi
      rw [mem_insert,not_or] at hi
      rw [(bg n i).2.2 hi.2]
      exact update_of_ne hi.1 _ _
end SimplexRemoval.Box
