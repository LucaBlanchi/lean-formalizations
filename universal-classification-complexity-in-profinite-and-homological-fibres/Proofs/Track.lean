module

public import Proofs.Registers
public import Proofs.Gate

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Track
open Multiplicative SemidirectProduct
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

abbrev Tags (B : Type) := B ⊕ ℤ ⊕ ℤ
abbrev Ax (B : Type) := B × ℤ × ℤ
abbrev W (B : Type) := FreeGroup (Tags B)

def action {ι : Type} (s : A → ι → ι) (h : ∀ i, s 0 i = i)
    (k : ∀ a b i, s (a+b) i = s a (s b i)) : Multiplicative A →* MulAut (FreeGroup ι) where
  toFun x := FreeGroup.freeGroupCongr {
    toFun := s x.toAdd
    invFun := s (-x.toAdd)
    left_inv := fun i => by rw [← k,neg_add_cancel,h]
    right_inv := fun i => by rw [← k,add_neg_cancel,h] }
  map_one' := by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map (s 0) w = w
    rw [show s 0 = _root_.id from funext h,FreeGroup.map.id]
  map_mul' x y := by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map (s (x.toAdd+y.toAdd)) w = FreeGroup.map (s x.toAdd) (FreeGroup.map (s y.toAdd) w)
    rw [FreeGroup.map.comp,show s (x.toAdd+y.toAdd) = s x.toAdd ∘ s y.toAdd from funext (k _ _)]

def slide (x : Ax B) : Tags B → Tags B :=
  Sum.elim (fun v => .inl (x.1+v)) (Sum.elim (fun l => .inr (.inl (x.2.1+l)))
    (fun r => .inr (.inr (x.2.2+r))))

def moves (B : Type) [AddCommGroup B] : Multiplicative (Ax B) →* MulAut (W B) :=
  action slide (by rintro (v|i|j) <;> simp [slide])
    (by rintro a b (v|i|j) <;> simp [slide,add_assoc])

def shifts (A : Type) [AddCommGroup A] : Multiplicative A →* MulAut (FreeGroup A) :=
  action (· + ·) zero_add add_assoc

abbrev World (B : Type) [AddCommGroup B] := SemidirectProduct (W B) (Multiplicative (Ax B)) (moves B)
abbrev Domain (A : Type) [AddCommGroup A] := SemidirectProduct (FreeGroup A) (Multiplicative A) (shifts A)

lemma slide_of (x : Multiplicative (Ax B)) (i : Tags B) :
    moves B x (FreeGroup.of i) = FreeGroup.of (slide x.toAdd i) := FreeGroup.map.of
lemma shift_of (x : Multiplicative A) (i : A) :
    shifts A x (FreeGroup.of i) = FreeGroup.of (x.toAdd+i) := FreeGroup.map.of

instance [Countable B] : Countable (World B) := by
  have : Countable (W B) := (show Function.Surjective (FreeGroup.mk (α := Tags B)) from
    fun w => by rcases w with ⟨l⟩; exact ⟨l,rfl⟩).countable
  have : Countable (Multiplicative (Ax B)) := inferInstanceAs (Countable (Ax B))
  exact Function.Injective.countable (f := fun x : World B => (x.left,x.right))
    fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def q (b : B) : W B := FreeGroup.of (.inl b)
def l (B : Type) (z : ℤ) : W B := FreeGroup.of (.inr (.inl z))
def r (B : Type) (z : ℤ) : W B := FreeGroup.of (.inr (.inr z))
def δ (B : Type) (v : ℤ × ℤ) := l B v.1 * (r B v.2)⁻¹

@[simp] lemma slide_q (x : Multiplicative (Ax B)) (b : B) :
    moves B x (q b) = q (x.toAdd.1+b) := slide_of x _
@[simp] lemma slide_l (x : Multiplicative (Ax B)) (z : ℤ) :
    moves B x (l B z) = l B (x.toAdd.2.1+z) := slide_of x _
@[simp] lemma slide_r (x : Multiplicative (Ax B)) (z : ℤ) :
    moves B x (r B z) = r B (x.toAdd.2.2+z) := slide_of x _
@[simp] lemma slide_delta (x : Multiplicative (Ax B)) (v : ℤ × ℤ) :
    moves B x (δ B v) = δ B (x.toAdd.2+v) := by simp [δ]

end Track

end ProfiniteFibres.Machine
