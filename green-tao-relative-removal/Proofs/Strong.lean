module
public import Proofs.Expand
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}


omit [∀ n, Nonempty (X n)] in theorem centered (l : LinearForms F m) (p : Valid P) (h : (P i).Nonempty)
    (a : ∀ n x, f n i x = m n i x - 1) (b : ∀ n j, j ≠ i → f n j = m n j) :
    Tendsto (fun n => val P (f n)) F (𝓝 0) := by
  let Q := update P i ∅
  have v : Valid Q := by
    intro j S k
    by_cases ne : j = i
    · simp [Q,ne] at k
    exact p j S (by simpa [Q,ne] using k)
  have e := expansion l i (P i) v (p i) (by simp [Q])
  rw [ite_eq_right h.ne_empty] at e
  convert e using 1
  ext n
  unfold val signed
  apply expect_congr rfl
  intro z _
  have o : other P (f n) i z = other Q (m n) i z :=
    prod_congr rfl fun j hj => by
      have q := (mem_erase.mp hj).1
      simp only [copies,Q,update_of_ne q,b n j q]
  rw [many_split P _ i,many_split Q _ i,o]
  simp [copies,Q,a,mul_comm]

theorem strong (l : LinearForms F m) (p : Valid P) (h : (P i).Nonempty)
    (a : ∀ n x, f n i x = m n i x - 1)
    (r : ∀ n j, j ≠ i → Face j (f n j)) (b : ∀ n j, j ≠ i → ∀ x, |f n j x| ≤ m n j x)
    (T : Finset J) (e : i ∉ T) (z : ∀ j ∈ T, Fresh P j)
    (d : ∀ n j, j ≠ i → j ∉ T → f n j = m n j) :
    Tendsto (fun n => val P (f n)) F (𝓝 0) := by
  induction T using Finset.induction_on generalizing P f with
  | empty => exact centered l p h a (fun n j ne => d n j ne (notMem_empty _))
  | @insert j T hj ih =>
    have ne : i ≠ j := by rintro rfl; exact e (mem_insert_self _ _)
    have w := z j (mem_insert_self _ _)
    let g (n : ℕ) := update (f n) j (m n j)
    have eq (n) (k) (u : k ≠ j) : g n k = f n k := update_of_ne u _ _
    have ee (n) : g n j = m n j := update_self _ _ _
    have t : Tendsto (fun n => val (step P j) (g n)) F (𝓝 0) := by
      apply ih (valid_step p j) _ _ _ _ _ _ _
      · exact h.mono (by simp [step,ne])
      · intro n x; rw [eq n i ne,a]
      · intro n k u
        by_cases q : k = j
        · subst k; rw [ee]; exact l.face _ _
        rw [eq n k q]; exact r _ _ u
      · intro n k u x
        by_cases q : k = j
        · subst k; rw [ee,abs_of_nonneg (l.nn _ _ _)]
        rw [eq n k q]; exact b n k u x
      · exact fun u => e (mem_insert_of_mem u)
      · exact fun k hk => fresh_step (by rintro rfl; contradiction) (z k (mem_insert_of_mem hk))
      · intro n k u hk
        by_cases q : k = j
        · subst k; exact ee n
        rw [eq n k q]; exact d n k u (by simp [q,hk])
    have m0 := (l.lin _ (valid_alone p j)).mul t
    rw [mul_zero] at m0
    exact sq_zero m0 (fun n => cs_step p w (r n j ne.symm) (l.face n j) (b n j ne.symm))
end SimplexRemoval.Box
