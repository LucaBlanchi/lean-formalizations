module
public import Proofs.Bands.Alternating

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

def orient (i : Bool) (a : Arrow I B) := if i then a.rev else a
def arc (φ : ∀ i, B →* A i) (i : Bool) (a : Arrow I B) := arrowMap (φ i) (orient i a)
def joint (a : Arrow I B) (i : Bool) := (orient i a).src
def link (i : Bool) (x y : I) (z : B) : Arrow I B := orient i ⟨x,y,z,false⟩
@[simp] lemma arc_link (i : Bool) (x y : I) (z : B) :
    arc φ i (link i x y z) = ⟨x,y,φ i z,false⟩ := by cases i <;> simp [arc,link,orient,arrowMap,Arrow.rev]
@[simp] lemma arc_reverse (i : Bool) (x y : I) (z : B) :
    arc φ (!i) (link i x y z) = ⟨y,x,(φ (!i) z)⁻¹,false⟩ := by
  cases i <;> simp [arc,link,orient,arrowMap,Arrow.rev]
@[simp] lemma joint_link (i : Bool) (x y : I) (z : B) :
    joint (link i x y z) i = x := by cases i <;>rfl
@[simp] lemma joint_reverse (i : Bool) (x y : I) (z : B) :
    joint (link i x y z) (!i) = y := by cases i <;>rfl

def patch (φ : ∀ i, B →* A i) (i : Bool) {x y u v : I}
    {w t : Word I (A i)} (h : Walk u w x) (g : Walk y t v)
    (a : 1 ≤ degree w) (b : 1 ≤ degree t) (z : B) : Run I A where
  side := i
  start := u
  stop := v
  arrows := w ++ ⟨x,y,φ i z,false⟩ :: t
  chain := h.join ⟨rfl,g⟩
  pos := by simp [degree] at *;omega

lemma patch_ready {x y u v : I} {w t : Word I (A i)} (h : Walk u w x) (g : Walk y t v)
    (a : 1 ≤ degree w) (b : 1 ≤ degree t) (z : B) :
    ready φ (patch φ i h g a b z) := by
  intro _
  change 2 ≤ degree (w ++ _ :: t)
  unfold degree at a b
  simp [degree];omega

lemma patch_same {x y u v : I} {w t : Word I (A i)} (h : Walk u w x) (g : Walk y t v)
    (a : 1 ≤ degree w) (b : 1 ≤ degree t) (z : B) :
    place φ (patch φ i h g a b z) =
      PushoutI.of i (wt w) * (PushoutI.of (!i) (φ (!i) z) * PushoutI.of i (wt t)) := by
  change PushoutI.of i (wt (w ++ ⟨x,y,φ i z,false⟩ :: t)) = _
  simp [PushoutI.of_apply_eq_base]

lemma disk_of_turn {x y : I} {w : Word I (A i)} (h : Walk x w y)
    (a : 2 ≤ degree w) (z : B) (e : φ i z = wt w) :
    Closed (w ++ [⟨y,x,(φ i z)⁻¹,false⟩]) ∧ good (w ++ [⟨y,x,(φ i z)⁻¹,false⟩]) :=
  ⟨⟨x,h.join ⟨rfl,rfl⟩⟩,by simp [good,e,degree] at *;assumption⟩

omit [∀ i, Group (A i)] in
lemma pick_side (i : Bool) (w : Word I (A i)) {x y : I} (h : Walk x w y)
    (a : 1 ≤ degree w) : takeSide i ⟨i,x,y,w,h,a⟩ = w := by simp [takeSide]

def Sheets (I : Type v) (A : Bool → Type u) := ∀ i, List (Word I (A i))
def leaf (i : Bool) (w : Word I (A i)) : Sheets I A :=
  fun j => if h : i = j then [h ▸ w] else []

lemma leaf_valid (i : Bool) (w : Word I (A i)) (hw : Closed w ∧ good w) :
    ∀ j, Disks (leaf (A := A) i w j) := by
  intro j
  by_cases e : i = j
  · subst j; simpa [leaf,Disks,valid] using hw
  simp [leaf,e,Disks,valid]

omit [∀ i, Group (A i)] in
lemma leaf_count (i : Bool) (w : Word I (A i)) :
    (leaf (A := A) i w false).length + (leaf (A := A) i w true).length = 1 := by
  cases i <;> simp [leaf]

end DiagonalAmalgam.Bands
