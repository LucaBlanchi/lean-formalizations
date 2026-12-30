module
public import Proofs.Bands.Estimate

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

def guard (φ : ∀ i, B →* A i) (l r : Bool) (w : Route I A) :=
  let v := if r then w else w.dropLast
  standard φ (if l then v else v.tail)

lemma std_add {w t : Route I A} :
    standard φ (w++t) ↔ standard φ w ∧ standard φ t :=
  ⟨fun h => ⟨fun _ ha => h _ (mem_append_left _ ha),fun _ ha => h _ (mem_append_right _ ha)⟩,
    fun ⟨h,k⟩ _ ha => (mem_append.mp ha).elim (h _) (k _)⟩

lemma std_first {a : Run I A} {w : Route I A} :
    standard φ (a::w) ↔ ready φ a ∧ standard φ w := by simp [standard]

lemma drop_join {α : Type*} (a : α) (l : List α) (b : α) (t : List α) :
    (a::(l++b::t)).dropLast = a::(l++(b::t).dropLast) := by
  change ((a::l)++b::t).dropLast = _
  rw [dropLast_append_of_ne_nil (by simp)]
  rfl

@[simp] lemma std_nil : standard φ ([] : Route I A) := by simp [standard]

lemma good_join (l r : Bool) (w t : Route I A) (a b c : Run I A)
    (hl : guard φ l false (w++[a])) (hr : guard φ false r (b::t)) (hc : ready φ c) :
    guard φ l r (w++c::t) := by
  cases w <;> cases t <;> cases l <;> cases r <;>
    simp [guard,drop_join,std_add,std_first,hc] at * <;> tauto

lemma guard_prepend {l r : Bool} (a : Run I A) {w : Route I A} (nw : w ≠ [])
    (h : guard φ true r w) (ha : l = true → ready φ a) :
    guard φ l r (a::w) := by
  obtain ⟨b,t,rfl⟩ := ne_nil_iff_exists_cons.mp nw
  cases l <;> cases r <;> simp [guard,std_first] at * <;> tauto

lemma guard_append {l r : Bool} (a : Run I A) {w : Route I A} (nw : w ≠ [])
    (h : guard φ l true w) (ha : r = true → ready φ a) :
    guard φ l r (w ++ [a]) := by
  obtain ⟨b,t,rfl⟩ := ne_nil_iff_exists_cons.mp nw
  cases l <;> cases r <;> simp [guard,drop_join,std_add,std_first] at * <;> tauto

def lastPort (k j : Bool) (y : I) := if j = k then [y] else []

structure Span (φ : ∀ i, B →* A i) (i j : Bool) (x y : I) (l r : Bool) (z : PushoutI φ)
    (S : ∀ k, Word I (A k)) (T : Bool → List I) (w : Route I A) : Prop where
  ne : w ≠ []
  walk : Across i x w (!j) y
  safe : guard φ l r w
  prod : value φ w = z
  items : ∀ k, stock k w ~ S k
  turns : ∀ k, tips k w ~ T k ++ lastPort k j y

def Travels (φ : ∀ i, B →* A i) (i j : Bool) (x y : I) (l r : Bool) (z : PushoutI φ)
    (S : ∀ k, Word I (A k)) (T : Bool → List I) :=
  ∃ w, Span φ i j x y l r z S T w

lemma perm_four {α : Type*} (a b c d : List α) :
    (a++b)++(c++d) ~ (a++c)++(b++d) := by
  simp only [append_assoc];exact (perm_append_comm_assoc _ _ _).append_left _

end DiagonalAmalgam.Bands
