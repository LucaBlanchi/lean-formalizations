module

public import Proofs.Geo.Words

/-! The equivariant drawing restricted to the deck subgroup. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def paint (h : Order N r) (q : n ≤ N) (v : Fin n → ZMod r) :=
  draw h.fine q (expand ∘ v)

lemma paint_map (h : Order N r) (hn : n ≤ N) (hm : m ≤ N)
    (v : Fin n → ZMod r) (f : Fin m ↪o Fin n) :
    (paint h hn v).comp (reindex f) = paint h hm (v ∘ f) :=
  draw_map h.fine hn hm _ f

lemma paint_stepShift (h : Order N r) (hn : n ≤ N)
    (v : Fin n → ZMod r) (a : ZMod r) :
    paint h hn (fun i => a + v i) = post (deck h a) (paint h hn v) := by
  simp only [paint,Function.comp_def,expand_add,draw_shift,deck]

lemma paint_vertex (h : Order N r) (q : n ≤ N)
    (v : Fin n → ZMod r) (i : Fin n) :
    paint h q v (StdSimplex.single i) = deck h (v i) (tip (by have := i.isLt; omega : 2*0 < N)) :=
  draw_vertex h.fine q _ _

end CyclicBar.Geo
