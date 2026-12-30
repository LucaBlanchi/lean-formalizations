module
public import Proofs.Permutations.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names
open MeasureTheory Topology
variable {G A : Type} {B : ℕ → Type} {π : ∀ p : ℕ, A → B p}
  [TopologicalSpace A]


lemma class_clopen
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (F : Finset G) (p : ℕ) (y : G → A) :
    IsClopen {x | agrees π F p x y} := by
  have E : {x | agrees π F p x y} =
      ⋂ g ∈ F, {x : G → A | π p (x g) = π p (y g)} := by ext; simp [agrees]
  rw [E]
  refine isClopen_biInter_finset fun g _ => ?_
  have h : Continuous (fun x : G → A => (x g, y g)) := (continuous_apply g).prodMk continuous_const
  exact (hc p).preimage h

variable [CompactSpace A]
lemma oscillation
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (f : C(G → A,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Finset G) (p : ℕ), ∀ x y, agrees π F p x y → ‖f x - f y‖ ≤ ε := by
  let X := (G → A) × (G → A)
  let W := fun i : G × ℕ => {z : X | π i.2 (z.1 i.1) ≠ π i.2 (z.2 i.1)}
  have hw (i) : IsOpen (W i) := by
    have hh : Continuous (fun z : X => (z.1 i.1,z.2 i.1)) :=
      ((continuous_apply i.1).comp continuous_fst).prodMk
        ((continuous_apply i.1).comp continuous_snd)
    exact ((hc i.2).preimage hh).compl.isOpen
  let C := {z : X | ε ≤ ‖f z.1 - f z.2‖}
  have cc : IsCompact C :=
    (isClosed_le continuous_const ((f.continuous.comp continuous_fst).sub
      (f.continuous.comp continuous_snd)).norm).isCompact
  have cover : C ⊆ ⋃ i, W i := by
    intro z hz
    by_contra hu
    have hh : z.1 = z.2 := by
      funext g
      exact hs _ _ fun p => of_not_not fun h => hu (Set.mem_iUnion.mpr ⟨(g,p),h⟩)
    change ε ≤ ‖f z.1 - f z.2‖ at hz
    rw [hh,sub_self,norm_zero] at hz
    exact he.not_ge hz
  obtain ⟨I,hI⟩ := cc.elim_finite_subcover W hw cover
  refine ⟨I.image Prod.fst,I.sup Prod.snd, ?_⟩
  intro x y heq
  by_contra! h
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hI (show (x,y) ∈ C from h.le))
  exact hu (hn _ _ (le_sup (f := Prod.snd) hi) _ _ (heq _ (mem_image_of_mem _ hi)))

end Names

end SoficEntropy.Permutations
