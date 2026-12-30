module

public import Proofs.Cross.Snip

/-! The cap test at degree zero and its injectivity in top degree. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma bd_vertex (x : Sing X 1) : bd (A:=A) (cell x) = cell (empty X) := by
  rw [bd_cell]
  simp [eq_empty (face _ _)]

lemma take_zero (x : Sing (X × Y) (m+1)) :
    takeFace m 0 x = post (footX X Y) x := by
  have t : initialD m 0 = id := by funext i;rfl
  apply ContinuousMap.ext
  intro u
  simp [takeFace,t,reindex,post,run]

namespace Orientation
variable {z : Sc A X (m+1)} (o : Orientation z)

lemma snip_start (w : Sc A (X × Y) (m+1)) :
    bd (o.snip 0 w) = o.eval (push (footX X Y) w) • cell (empty Y) := by
  have t : bd.comp (o.snip (Y:=Y) 0) =
      (o.eval.comp (push (footX X Y))).smulRight (cell (empty Y)) := by
    refine cell_ext fun x => ?_
    rw [LinearMap.comp_apply,snip_cell,map_smul,bd_vertex,take_zero,
      LinearMap.smulRight_apply,LinearMap.comp_apply,push_cell]
  exact LinearMap.congr_fun t w

lemma snip_width (w : Sc A (X × Y) (m+n+1)) :
    (o.snip n w).support.card ≤ w.support.card := by
  have t (x : Sing (X × Y) (m+n+1)) : (o.snip n (cell x)).support.card ≤ 1 := by
    rw [o.snip_cell]
    exact (card_le_card Finsupp.support_smul).trans (card_cell _)
  simpa using card_linear _ _ t w

def probe (Y : Type) [TopologicalSpace Y] : Probe A X Y m where
  cut n := o.snip n
  comm := o.snip_bd
  inside := by
    intro S n w h
    refine h.map (f:=o.snip n) fun x q => ?_
    rw [snip_cell]
    exact (carries_cell (show Within S (dropFace m n x) from fun y => q (reindex _ y))).smul _
  first := by
    intro w e h
    apply o.detect (e.push _)
    rw [o.snip_start] at h
    simpa [cell] using congrArg (fun c : Sc A Y 0 => c (empty Y)) h

lemma snip_detect (l : 0 < m)
    (g : ∀ i, m+1 < i → High A (Set.univ : Set X) i)
    (t : Depth (n+1) (Set.univ : Set Y))
    {w : Sc A (X × Y) (m+n+1)} (e : Cycle w) (h : Fills Set.univ (o.snip n w)) :
    Fills Set.univ w :=
  (o.probe Y).injective l g t w (inside_univ _) e h

end Orientation

end CyclicBar.Geo
