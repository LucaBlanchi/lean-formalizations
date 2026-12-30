module
public import Proofs.Permutations.Names

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

variable [TopologicalSpace A] [CompactSpace A]

omit [∀ p, Fintype (B p)] in
theorem uniformity
    (hn : ∀ p q, p ≤ q → ∀ x y, π q x = π q y → π p x = π p y)
    (hs : ∀ x y, (∀ p, π p x = π p y) → x = y)
    (hc : ∀ p, IsClopen {z : A × A | π p z.1 = π p z.2})
    (hd : Continuous (fun z : (G → A) × (G → A) => d z.1 z.2))
    (h0 : ∀ x, d x x = 0) (hp : ∀ x y, x ≠ y → 0 < d x y) :
    Compatible π d := by
  let X := (G → A) × (G → A)
  let W := fun (g : G) p => {z : X | π p (z.1 g) ≠ π p (z.2 g)}
  have hw (g : G) (p : ℕ) : IsClopen (W g p) := by
    have hh : Continuous (fun z : X => (z.1 g,z.2 g)) :=
      ((continuous_apply g).comp continuous_fst).prodMk
        ((continuous_apply g).comp continuous_snd)
    exact ((hc p).preimage hh).compl
  refine ⟨h0, hn, ?_, ?_⟩
  · intro p
    by_cases h : (W 1 p).Nonempty
    · obtain ⟨z,hz,hmin⟩ := (hw 1 p).isClosed.isCompact.exists_isMinOn h hd.continuousOn
      have hh : z.1 ≠ z.2 := fun e => hz (congrArg (fun x : G → A => π p (x 1)) e)
      refine ⟨_,hp _ _ hh,fun x y hxy => ?_⟩
      exact of_not_not fun hne => hxy.not_ge (hmin (show (x,y) ∈ W 1 p from hne))
    · exact ⟨1,one_pos,fun x y _ => of_not_not fun hne => h ⟨(x,y),hne⟩⟩
  · intro ε hε
    let C := {z : X | ε ≤ d z.1 z.2}
    let U := fun i : G × ℕ => W i.1 i.2
    have hc' : IsCompact C := (isClosed_le continuous_const hd).isCompact
    have cover : C ⊆ ⋃ i, U i := by
      intro z hz
      by_contra hu
      have hh : z.1 = z.2 := by
        funext g
        exact hs _ _ fun p => of_not_not fun h =>
          hu (Set.mem_iUnion.mpr ⟨(g,p),h⟩)
      change ε ≤ d z.1 z.2 at hz
      rw [hh,h0] at hz
      exact hε.not_ge hz
    obtain ⟨I,hI⟩ := hc'.elim_finite_subcover U (fun i => (hw i.1 i.2).isOpen) cover
    refine ⟨I.image Prod.fst,I.sup Prod.snd, ?_⟩
    intro x y he
    by_contra! h
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hI (show (x,y) ∈ C from h))
    exact hu (hn _ _ (le_sup (f := Prod.snd) hi) _ _ (he _ (mem_image_of_mem _ hi)))


end Names

end SoficEntropy.Permutations
