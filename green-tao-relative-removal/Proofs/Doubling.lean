module
public import Proofs.RealAverage
public import Proofs.Copies
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
variable {P : Pattern J} {j : J} {f m : Family J X}

section
omit [Fintype X] [Nonempty X]
omit [Fintype J] in theorem valid_step (s : Valid P) (j : J) : Valid (step P j) := by
  intro i S h
  unfold step at h
  split at h
  · exact s i S h
  rcases mem_union.mp h with e|e
  · exact s i S e
  obtain ⟨T,ht,rfl⟩ := mem_image.mp e
  simp_all [s i T ht]

omit [Fintype J] in theorem fresh_step {i : J} (ne : i ≠ j) (s : Fresh P i) :
    Fresh (step P j) i := by
  intro a S h
  unfold step at h
  split at h
  · exact s a S h
  rcases mem_union.mp h with e|e
  · exact s a S e
  obtain ⟨T,ht,rfl⟩ := mem_image.mp e
  simp [s a T ht,ne]

omit [Fintype J] in theorem valid_alone (s : Valid P) (j : J) : Valid (alone P j) := by
  intro i S h
  unfold alone at h
  split at h
  · exact s i S h
  simp at h

theorem many_split (P : Pattern J) (f : Family J X) (j : J) (p : Pair J X) :
    many P f p = copies P f j p * other P f j p :=
  (mul_prod_erase _ (fun i => copies P f i p) (mem_univ j)).symm

theorem step_eq (a : Fresh P j) (m f : Family J X) (p : Pair J X) :
    many (step P j) (update f j (m j)) p =
      copies P m j p * (other P f j p * other P f j (flip j p)) := by
  rw [many_split _ _ j]
  congr 1
  · simp [copies,step]
  unfold other
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  have d : Disjoint (P i) ((P i).image (insert j)) := by
    apply disjoint_left.mpr
    rintro S h k
    obtain ⟨T,_,rfl⟩ := mem_image.mp k
    exact a i _ h (mem_insert_self _ _)
  have r : Set.InjOn (insert j) (P i : Set (Finset J)) := by
    intro S hs T ht e
    simpa [a i S hs,a i T ht] using congrArg (fun u : Finset J => u.erase j) e
  simp only [copies,step,ite_eq_right ne,update_of_ne ne,prod_union d,prod_image r]
  congr 1
  exact prod_congr rfl fun S hs => congrArg (f i) (switch_mix p (a i S hs)).symm
end

attribute [local instance] SimplexRemoval.realCharZero in
def val (P : Pattern J) (f : Family J X) := 𝔼 p, many P f p

theorem cs_step (s : Valid P) (a : Fresh P j) (t : Face j (f j))
    (u : Face j (m j)) (b : ∀ x, |f j x| ≤ m j x) :
    val P f ^ 2 ≤ val (alone P j) m * val (step P j) (update f j (m j)) := by
  have l (p : Pair J X) (x : X) : other P f j (flip j (put j p x)) =
      other P f j (flip j p) :=
    other_eq a _ (by simp [flip,put]) (fun i h => by simp [flip,put,h])
  have k (p : Pair J X) : avg j (other P f j) (flip j p) = avg j (other P f j) p := by
    apply expect_congr rfl
    intro x _
    exact other_eq a _ (by simp [flip,put]) (fun i h => by simp [flip,put,h])
  unfold val
  simp only [alone_eq,step_eq a,many_split P f j]
  exact doubled (cp_skip s t) (cp_skip s u) (cp_bound P b) (cp_flip a u) l k
end SimplexRemoval.Box
