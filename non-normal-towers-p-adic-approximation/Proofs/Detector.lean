module

public import Proofs.Completion

/- A finite p-detector is a permutation action with p-power orders.
One extra illuminated coordinate detects a new letter prepended to a
reduced word. This proves the needed Gruenberg special case directly. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

def Residual (p : ℕ) (Γ : Type) [Group Γ] :=
  ∀ g : Γ, g ≠ 1 → ∃ N : Subgroup Γ, Basic p N ∧ g ∉ N

variable {p : ℕ} [hp : Fact p.Prime] {Γ X : Type} [Group Γ]

lemma kernel_basic [Finite X] {α : Motion Γ X} (h : HasPOrders p α) : Basic p α.ker := by
  apply Basic.ker
  rintro ⟨_,g,rfl⟩
  obtain ⟨n,hn⟩ := h g
  exact ⟨n, Subtype.ext hn⟩

omit hp in
lemma dense_injective {Γ : Type} [Group Γ] (h : Residual p Γ) :
    Function.Injective (embedding p Γ) := by
  intro g b he
  by_contra hne
  obtain ⟨N,hn,hN⟩ := h (g⁻¹*b) (by rwa [Ne,inv_mul_eq_one])
  apply hN
  rw [← embedding_eq (N := ⟨N,hn⟩)]
  simp [he]

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]
omit hp

def read (l : List (Sigma B)) := (l.map fun a => (CoprodI.of a.snd : CoprodI B)).prod

def Quiet (α : Motion (CoprodI B) X) (x : X) (flag : X → Prop) :
    List (Sigma B) → Prop
  | [] => True
  | _::l => ¬flag (α (read l) x) ∧ Quiet α x flag l

structure Beacon (p : ℕ) (w : CoprodI.Word B) where
  X : Type
  finite : Finite X
  α : Motion (CoprodI B) X
  start : X
  flag : X → Prop
  orders : HasPOrders p α
  last : flag (α w.prod start)
  quiet : Quiet α start flag w.toList
  fixed : ∀ i, w.fstIdx ≠ some i → ∀ g : B i, ∀ y, flag (α (CoprodI.of g) y) ↔ flag y

def blank (p : ℕ) (B : ι → Type) [∀ i, Group (B i)] : Beacon p (CoprodI.Word.empty (M := B)) :=
  { X := Unit
    finite := inferInstance
    α := 1
    start := ()
    flag := fun _ => True
    orders := fun _ => ⟨0,by simp⟩
    last := trivial
    quiet := trivial
    fixed := by simp }

namespace Beacon

variable {w : CoprodI.Word B} (b : Beacon p w)
variable {Q : Type} [Group Q] {i : ι}

def partialMap (f : B i →* Q) (j : ι) : B j →* Q :=
  if h : j = i then h.symm ▸ f else 1

structure Extension (p : ℕ) {w : CoprodI.Word B} (b : Beacon p w) (i : ι)
    (Q : Type) [Group Q] where
  f : B i →* Q
  next : w.fstIdx ≠ some i
  order : IsPGroup p Q

namespace Extension

variable (e : Extension p b i Q)

def shift {j : ι} (g : B j) (y : b.X) : Q :=
  if b.flag y then partialMap e.f j g else 1

lemma shifts_mul {j : ι} (g h : B j) (y : b.X) :
    e.shift b (g*h) y = e.shift b g (b.α (CoprodI.of h) y) * e.shift b h y := by
  by_cases he : j = i
  · subst j; by_cases hf : b.flag y <;> simp [shift,hf,b.fixed i e.next]
  · simp [shift,partialMap,he]

def advance {j : ι} (g : B j) (y : b.X × Q) :=
  (b.α (CoprodI.of g) y.1, e.shift b g y.1 * y.2)

lemma advance_mul {j : ι} (g h : B j) (y : b.X × Q) :
    e.advance b (g*h) y = e.advance b g (e.advance b h y) := by
  simp [advance,shifts_mul,mul_assoc]

lemma advance_one (j : ι) (y : b.X × Q) :
    e.advance b (1 : B j) y = y := by simp [advance,shift]

def componentAction (j : ι) : Motion (B j) (b.X × Q) where
  toFun g :=
    { toFun := e.advance b g
      invFun := e.advance b g⁻¹
      left_inv := fun y => by rw [← e.advance_mul b,inv_mul_cancel,e.advance_one b]
      right_inv := fun y => by rw [← e.advance_mul b,mul_inv_cancel,e.advance_one b] }
  map_one' := Equiv.ext (e.advance_one b j)
  map_mul' g h := Equiv.ext (e.advance_mul b g h)

def action : Motion (CoprodI B) (b.X × Q) :=
  CoprodI.lift (e.componentAction b)

lemma action_of {j : ι} (g : B j) (y : b.X) (z : Q) :
    e.action b (CoprodI.of g) (y,z) = (b.α (CoprodI.of g) y,e.shift b g y*z) := by
  rw [action, CoprodI.lift_of]; rfl

end Extension

end Beacon

end NonNormalTower
