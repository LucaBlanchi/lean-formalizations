module

public import Proofs.Gains.Board
import Mathlib.Tactic.Linarith

/-! A label for every path, and the total mass in each fiber. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

variable {B j : ℕ} {a : Trace B} {b : Board} {z y x w : Mask} {A : Label}

abbrev Path (a : Trace B) (z : Mask) := Walk a B z

def fiber (a : Trace B) (l : Mask → Label) (A : Label) := (paths a B).filter fun z => l z = A

@[simp] lemma mem_fiber {l : Mask → Label} : z ∈ fiber a l A ↔ Path a z ∧ l z = A := by
  simp [fiber,Path]

structure Coding (b : Board) (a : Trace B) (j : ℕ) where
  lab : Mask → Label
  ok : ∀ {z}, Path a z → lab z ∈ b.labels
  close : ∀ {z}, Path a z →
    dist a z ≤ b.weight (lab z) + radius b.s ∧ b.weight (lab z) ≤ dist a z + radius b.s
  mass : ∀ A ∈ b.labels, ∑ z ∈ fiber a lab A, 2^exponent a b.m j z = 2^(b.place A + (B+a.t B))
  few : (long a (threshold b.s) B).card ≤ j
  size : B ≤ 6*b.s
  excess : j ≤ b.s

lemma coding (e : Ends a b.m j b.n) (l : j ≤ b.s) (s : B ≤ 6*b.s) :
    Nonempty (Coding b a j) := by
  let g := fun A => b.place A + (B+a.t B)
  have hg : Set.InjOn g b.labels := fun _ h _ k t => b.injective h k (Nat.add_right_cancel t)
  have eq : ∑ z ∈ paths a B, 2^exponent a b.m j z = ∑ A ∈ b.labels, 2^g A := by
    rw [path_sum e,b.expansion,sum_mul]
    exact sum_congr rfl fun _ _ => (pow_add _ _ _).symm
  obtain ⟨L,h,t⟩ := carry hg eq
  refine ⟨L,fun w => (h _ (mem_paths.mpr w)).1,?_,?_,long_count e b.leading s,s,l⟩
  · intro z hz
    obtain ⟨u,v,w⟩ := h z (mem_paths.mpr hz)
    have len : (paths a B).card ≤ 2^(6*b.s) :=
      (paths_bound _ _).trans (Nat.pow_le_pow_right (by decide) s)
    have bound := b.bound _ u
    have d := hz.clock
    have p : b.place (L z) + b.weight (L z) = b.m + b.bonus (L z) :=
      Nat.sub_add_cancel (b.fits _ u)
    have r : exponent a b.m j z + dist a z = b.m+j+a.t B := Nat.sub_add_cancel (by omega)
    unfold g at v w
    unfold radius
    have := Nat.zero_le (2^(6*b.s))
    constructor <;> omega
  intro A hA
  rw [fiber,sum_filter]
  exact t _ hA

namespace Coding
variable (c : Coding b a j)

lemma onto (h : A ∈ b.labels) : ∃ z, Path a z ∧ c.lab z = A := by
  have p := c.mass A h
  have ne : (fiber a c.lab A).Nonempty := by
    by_contra! e
    rw [e,sum_empty] at p
    exact (Nat.ne_of_gt (pow_pos (by decide : 0 < 2) _)) p.symm
  obtain ⟨z,hz⟩ := ne
  exact ⟨z,mem_fiber.mp hz⟩

lemma exchange (p : Path a z) (q : Path a y) (r : Path a x) (t : Path a w)
    (e : dist a z + dist a y = dist a x + dist a w) :
    ∀ u, bit (c.lab z) u + bit (c.lab y) u = bit (c.lab x) u + bit (c.lab w) u := by
  obtain ⟨pz,pz'⟩ := c.close p
  obtain ⟨py,py'⟩ := c.close q
  obtain ⟨px,px'⟩ := c.close r
  obtain ⟨pw,pw'⟩ := c.close t
  refine b.sep _ (c.ok p) _ (c.ok q) _ (c.ok r) _ (c.ok t) ?_ ?_ <;>
    change b.weight _ + b.weight _ ≤ b.weight _ + b.weight _ + _ <;> omega

lemma empty : c.lab ∅ = ∅ := by
  obtain ⟨p,q⟩ := c.close (Gains.empty a le_rfl)
  simp [dist] at q
  exact b.eq (c.ok (Gains.empty _ le_rfl)) b.zero
    (by rw [Board.weight,total_empty];change b.weight _ ≤ _;omega)
    (by rw [Board.weight,total_empty];omega)

end Coding
end ChainLengths.Gains
