module
public import Proofs.Amalgam

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
structure Arrow (I : Type v) (G : Type u) where
  src : I
  dst : I
  val : G
  seam : Bool

variable {I : Type v} {G : Type u} [Group G]
abbrev Word (I : Type v) (G : Type u) := List (Arrow I G)

def Arrow.rev (a : Arrow I G) : Arrow I G := ⟨a.dst,a.src,a.val⁻¹,a.seam⟩
@[simp] theorem Arrow.rev_rev (a : Arrow I G) : a.rev.rev = a := by
  cases a; simp [Arrow.rev]

section
omit [Group G]
def Walk (x : I) : Word I G → I → Prop
  | [], y => x = y
  | a::w,y => x = a.src ∧ Walk a.dst w y

@[simp] lemma walk_nil (x y : I) : Walk x ([] : Word I G) y ↔ x = y := Iff.rfl
@[simp] lemma walk_cons (x y : I) (a : Arrow I G) (w : Word I G) :
    Walk x (a::w) y ↔ x = a.src ∧ Walk a.dst w y := Iff.rfl

lemma walk_append (x y : I) (w t : Word I G) :
    Walk x (w ++ t) y ↔ ∃ z, Walk x w z ∧ Walk z t y := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih => simp only [cons_append,walk_cons,ih]; simp only [and_assoc,exists_and_left]

lemma Walk.join {x y z : I} {w t : Word I G} (h : Walk x w y) (k : Walk y t z) :
    Walk x (w++t) z := (walk_append _ _ _ _).mpr ⟨_,h,k⟩

def Closed (w : Word I G) := ∃ x, Walk x w x
lemma closed_cons (a : Arrow I G) (w : Word I G) : Closed (a::w) ↔ Walk a.dst w a.src := by
  simp [Closed]
lemma closed_rot (w t : Word I G) : Closed (w++t) ↔ Closed (t++w) := by
  simp only [Closed,walk_append]
  exact ⟨fun ⟨x,y,h,k⟩ => ⟨y,x,k,h⟩,fun ⟨x,y,h,k⟩ => ⟨y,x,k,h⟩⟩

def valid (F : List (Word I G)) := ∀ w ∈ F, Closed w

end
def wt (w : Word I G) : G := (w.map Arrow.val).prod
def degree (w : Word I G) := (w.filter Arrow.seam).length

@[simp] lemma wt_nil : wt ([] : Word I G) = 1 := rfl
@[simp] lemma wt_cons (a : Arrow I G) (w : Word I G) : wt (a::w) = a.val * wt w := rfl
@[simp] lemma wt_append (w t : Word I G) : wt (w++t) = wt w * wt t := by simp [wt]
omit [Group G] in
@[simp] lemma degree_append (w t : Word I G) : degree (w++t) = degree w + degree t := by simp [degree]
omit [Group G] in
lemma degree_cons {a : Arrow I G} (ha : a.seam = true) (w : Word I G) :
    degree (a::w) = degree w + 1 := by simp [degree,ha]

def sumOn {α β : Type*} [AddCommMonoid β] (q : α → β) (F : List α) := (F.map q).sum
@[simp] lemma sumOn_cons {α β : Type*} [AddCommMonoid β] (q : α → β) (a : α) (F : List α) :
    sumOn q (a::F) = q a + sumOn q F := by simp [sumOn]
@[simp] lemma sumOn_append {α β : Type*} [AddCommMonoid β] (q : α → β) (F E : List α) :
    sumOn q (F++E) = sumOn q F + sumOn q E := by simp [sumOn]
lemma sumOn_eq {α β : Type*} [AddCommMonoid β] (q : α → β) {F E : List α} (h : F ~ E) :
    sumOn q F = sumOn q E := (h.map _).sum_eq

end DiagonalAmalgam.Bands
