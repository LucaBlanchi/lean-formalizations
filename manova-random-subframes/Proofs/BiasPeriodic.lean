module

public import Proofs.BiasCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}
open scoped Fin.CommRing
variable {r : ℕ} [NeZero r] {V : Type} [DecidableEq V] {f : Cycle r → V}

abbrev periodic (r : ℕ) := Setoid.ker (@project r)

theorem no_turn (h : good f) (hn : ∀ i, ¬ turns f i) :
    Setoid.ker f = periodic r := by
  obtain ⟨y,hy,he,ha|ha⟩ := h.prev (hn 0)
  · have hh (i : Cycle r) : f i = f (y+i) := by
      simpa using h.translate he.symm ha i
    have hu : y+y=0 := by
      have hk := h.2.1.two hy he (hh y).symm
      exact hk.resolve_left fun he => hy (add_left_cancel (he.trans (add_zero y).symm))
    have hv := (double_zero y hu).resolve_left hy
    subst y
    have hg (i : Cycle r) : f i = f (i+half r) := by rw [add_comm];exact hh i
    apply Setoid.ext
    intro x z
    change f x = f z ↔ project x = project z
    rw [project_eq]
    constructor
    · exact fun hz => h.2.1.two (by simp [half_ne]) (hg z) hz
    rintro (rfl|rfl)
    · rfl
    exact (hg _).symm
  have hh (i : Cycle r) : f i = f (y-i) := by simpa using h.mirror he.symm ha i
  obtain ⟨k,hk|hk⟩ := half_split y
  · exact (hn k ((hh (k-1)).trans (by rw [hk];congr 1;abel))).elim
  exact (h.1 k ((hh k).trans (by rw [hk];congr 1;abel))).elim

theorem project_surj (r : ℕ) : Surjective (@project r) := fun i => ⟨_,project_first i⟩

theorem degree_double (r : ℕ) [NeZero r] (x : Fin r) : degree (@project r) x = 2 := by
  have he : univ.filter (fun i : Cycle r => project i = x) = {firstHalf x,secondHalf x} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact (project_first x ▸ project_eq i (firstHalf x) : project i = x ↔ _).trans (by rw [first_shift])
  have hn : firstHalf x ≠ secondHalf x := by
    rw [←first_shift]
    simp [half_ne]
  rw [degree,he]
  simp [hn]

theorem project_next (i : Cycle r) : project (i+1) = project i + 1 := by
  have hp := r_pos r
  have h (x : Fin r) : project (firstHalf x + 1) = x+1 := by
    have he : (firstHalf x + 1).val = x.val+1 := by
      rw [Fin.val_add,show (1:Cycle r).val=1%(2*r) from rfl, Nat.mod_eq_of_lt (show 1 < 2*r by omega),Nat.mod_eq_of_lt (by
        change x.val+1 < 2*r;omega)]
      rfl
    by_cases hr : r=1
    · subst r;exact Subsingleton.elim ..
    ext
    rw [Fin.val_add,show (1:Fin r).val=1%r from rfl,Nat.mod_eq_of_lt (show 1 < r by omega)]
    unfold project
    simp only [he]
    split
    · next hu => rw [Nat.mod_eq_of_lt hu]
    next hu =>
      rw [Nat.mod_eq_sub_mod (le_of_not_gt hu),Nat.mod_eq_of_lt (by omega)]
  rcases split_cycle i with hi|hi
  · conv => lhs;rw [hi,h]
  conv => lhs;rw [hi,←first_shift,add_right_comm,project_shift,h]


end Bias

end ManovaMoments
