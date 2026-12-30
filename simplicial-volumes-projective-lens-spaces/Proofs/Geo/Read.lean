module

public import Proofs.Geo.Paint

/-! Reading words from singular simplices and their right inverse on the top skeleton. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def label (h : Order N r) (x : Sphere N) :=
  tag h (n:=1) (ContinuousMap.const _ x)

lemma label_deck (h : Order N r) (a : ZMod r) (x : Sphere N) :
    label h (deck h a x) = a + label h x :=
  by
    unfold label
    rw [←tag_deck]
    congr 1

def labels (h : Order N r) (x : Sing (Sphere N) n) :=
  fun i => label h (x (StdSimplex.single i))

def read (x : Sing (Lens h) (n+1)) := edges (labels h (chosen x))

lemma read_length (x : Sing (Lens h) (n+1)) : (read x).length = n := edges_len _

lemma read_post (h : Order N r) (x : Sing (Sphere N) (n+1)) :
    read (post (πL h) x) = edges (labels h x) := by
  obtain ⟨a,e⟩ := lift_unique (project_chosen (post (πL h) x))
  rw [read,←e]
  have z : labels h (post (deck h a) x) = fun i => a + labels h x i :=
    funext fun _ => label_deck h a _
  rw [z,edges_add]

lemma read_face (x : Sing (Lens h) (n+2)) (i : Fin (n+2)) :
    read (face i x) = edges (labels h (chosen x) ∘ i.succAbove) := by
  have e : face i x = post (πL h) (face i (chosen x)) := by rw [post_face,project_chosen]
  rw [e,read_post]
  apply congrArg
  funext j
  change label h (chosen x (reindex i.succAbove (StdSimplex.single j))) =
    label h (chosen x (StdSimplex.single (i.succAbove j)))
  rw [show reindex i.succAbove (StdSimplex.single j) = StdSimplex.single (i.succAbove j) from
    StdSimplex.map_single _ _]

lemma signed_read (x : Sing (Lens h) (n+2)) (f : Word (ZMod r) → A) :
    signed f (read x) = ∑ i, (-1:A)^i.val * f (read (face i x)) := by
  simp only [read_face]
  exact signed_eq f (labels h (chosen x))

def realize (h : Order N r) (q : n+1 ≤ N) (w : Word (ZMod r)) (e : w.length = n) :
    Sing (Lens h) (n+1) := post (πL h) (paint h q (edges_all w e).choose)

lemma realize_edges (h : Order N r) (q : n+1 ≤ N) (v : Fin (n+1) → ZMod r) :
    realize h q (edges v) (edges_len v) = post (πL h) (paint h q v) := by
  unfold realize
  obtain ⟨a,e⟩ := edges_det _ v (edges_all _ (edges_len v)).choose_spec
  rw [e,paint_stepShift,post_deck]

lemma read_paint (h : Order N r) (q : n+1 ≤ N) (v : Fin (n+1) → ZMod r) :
    read (post (πL h) (paint h q v)) = edges v := by
  rw [read_post]
  let a := label h (tip (by omega : 2*0 < N))
  have e : labels h (paint h q v) = fun i => a + v i := by
    funext i
    rw [labels,paint_vertex,label_deck,add_comm]
  rw [e,edges_add]

lemma read_realize (h : Order N r) (q : n+1 ≤ N) (w : Word (ZMod r)) (e : w.length = n) :
    read (realize h q w e) = w := by
  rw [realize,read_paint]
  exact (edges_all w e).choose_spec

lemma realize_face (h : Order N r) (q : n+2 ≤ N) (v : Fin (n+2) → ZMod r)
    (i : Fin (n+2)) :
    face i (post (πL h) (paint h q v)) =
      realize h (by omega : n+1 ≤ N) (edges (v ∘ i.succAbove)) (edges_len _) := by
  rw [realize_edges,←post_face]
  exact congrArg (post (πL h)) (paint_map h q _ v i.succAboveOrderEmb)

end CyclicBar.Geo
