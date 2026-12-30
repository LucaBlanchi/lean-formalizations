module

public import Proofs.Disc.SpunCycle

/-! The word read on each spinning tetrahedron. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

def vertexCode (s : ℕ) (x : Site p) : ZMod (p*s) :=
  injectLabel s x.1 + (x.2.val : ZMod (p*s))

lemma spin_vertex (i : Fin 2) (x : ZMod p) (z : Sphere 4) :
    spin (p*s) (moment (StdSimplex.single i)) (deck (allowed_odd 1 p) x z) =
      deck (allowed_odd 1 (p*s)) (vertexCode s (x,i)) z := by
  have t : spin (p*s) (moment (StdSimplex.single i)) z =
      deck (allowed_odd 1 (p*s)) (↑i.val) z := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [moment_zero,spin_zero,Fin.val_zero,Nat.cast_zero,deck_zero]
      rfl
    rw [moment_one,spin_one,Fin.val_one,Nat.cast_one]
  rw [spin_label,t,vertexCode,deck_add,ContinuousMap.comp_apply]

lemma spun_word (e : n+1 ≤ 4) (v : Fin (n+1) → Site p) :
    read (spun s e (Prod.fst ∘ v) (Prod.snd ∘ v)) = edges (vertexCode s ∘ v) := by
  rw [spun,read_post]
  let a := label (allowed_odd 1 (p*s)) (tip (by decide : 2*0 < 4))
  have g : labels (allowed_odd 1 (p*s)) (rising s e (Prod.fst ∘ v) (Prod.snd ∘ v)) =
      fun i => a + (vertexCode s ∘ v) i := by
    funext i
    change label _ (spin _ (moment (StdSimplex.map _ (StdSimplex.single i)))
      (paint _ _ _ (StdSimplex.single i))) = _
    rw [StdSimplex.map_single,paint_vertex,spin_vertex,label_deck,add_comm]
    rfl
  rw [g,edges_add]

lemma pair_slab (f : Word (ZMod (p*s)) → A) (x y z w : Site p) :
    pair (allowed_odd 1 (p*s)) 3 f (tetSlab s x y z w) =
      f [vertexCode s y - vertexCode s x,vertexCode s z - vertexCode s y,
        vertexCode s w - vertexCode s z] := by
  rw [tetSlab,slab,pair_cell,spun_word]
  rfl

lemma pair_hopf (f : Word (ZMod (p*s)) → A) (i : ZMod p) :
    pair (allowed_odd 1 (p*s)) 3 f (hopfPrism s 0 1 (1+i)) =
      f [injectLabel s (1:ZMod p),injectLabel s i,1] -
      f [injectLabel s (1:ZMod p),1,injectLabel s i] +
      f [1,injectLabel s (1:ZMod p),injectLabel s i] := by
  have g : injectLabel s (0:ZMod p) = 0 := by simp [injectLabel]
  rw [hopfPrism,map_add,map_sub,pair_slab,pair_slab,pair_slab]
  simp [vertexCode,inject_add,g]

end CyclicBar.Geo
