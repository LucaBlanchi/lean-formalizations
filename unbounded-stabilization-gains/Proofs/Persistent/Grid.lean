module

public import Proofs.Persistent.Delay
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! A grid of dimension exactly d−1 on a fixed shell. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {k b d w L r A N : ℕ} {η : ℝ}

def mass (A k b : ℕ) := total (model A k) (ends k b)

lemma mass_pos (p : 0 < k) (A b : ℕ) : 0 < mass A k b :=
  lt_of_lt_of_le (model_pos A k pivot)
    (single_le_sum (f:=model A k) (fun _ _ => Nat.zero_le _) (pivot_in p b))

def reserve (k : ℕ) := 20*radius (budget k)+4*margin (budget k)+budget k+10

lemma count_grid (g : b ≤ 3) (l : cost A ≤ k) (a : 100 ≤ A) (save : 100 ≤ η*A)
    (m : reserve k ≤ w) (t : 20*((4*k+b)*L+r) ≤ w)
    (e : w * mass A k b + r = N+k) :
    ∃ S : Finset ℕ, S.card = L^(4*k+b-1) ∧ ∀ n ∈ S, Good η (1/(cost A:ℝ)) N (4*k+b) n := by
  have p : 0 < k := by have := (cost_lo A).trans l;omega
  have slice : Slice (tiles k b) (ends k b) pivot (model A k) w r L :=
    ⟨rim_sub _ _,pivot_in p _,fun u _ => model_pos _ _ _,by rw [card_tiles];exact t⟩
  let X := Choices (tiles k b) pivot L
  let P (f : X) := adjust (model A k) (ends k b) w r f
  let F (f : X) := integer (P f) (range k) (extra k b)
  unfold reserve at m
  have large := unitScale_le w k
  have room : 20*radius (budget k)+1 ≤ w := by omega
  have near (f : X) : Near (P f) (model A k) (tiles k b) w := slice.near _
  have win (f : X) := (near f).window g a (by omega)
  have pad (f : X) := (win f).toPadded ((near f).spread (tiles_in _ g) room)
    (by omega) (by unfold budget;omega)
  have fit (f : X) : top (P f) (range k) (extra k b) = N := by
    have h : total (P f) (ends k b) = N+k := (slice.top_eq f).trans e
    rw [ends,(padding_extra _ _).rim_eq (pad f).cone,card_range] at h
    omega
  have inj : Function.Injective F := by
    intro f h eq
    exact slice.unique (identify (pad f) (pad h) (near f) (near h) (tiles_in _ g) room
      ((fit f).trans (fit h).symm) eq)
  refine ⟨univ.image F,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ]
    simp [X,Choices,card_erase_of_mem (pivot_tile p b),card_tiles]
  intro n hn
  obtain ⟨f,_,rfl⟩ := mem_image.mp hn
  exact (win f).good (pad f) g l (by omega) (fit f) save

end ChainLengths.Gains
