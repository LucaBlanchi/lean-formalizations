module

public import Proofs.CircularOrder

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical

lemma as_point (x : Line) : atPt (ofLex x).1 (ofLex x).2 = x := rfl
lemma points {P : Line → Prop} (h : ∀ n x, P (atPt n x)) (x : Line) : P x := h _ _
lemma shift_at (n m : ℤ) (x : Pt) : shift n (atPt m x) = atPt (n+m) x := rfl
lemma shift_shift (n m : ℤ) (x : Line) : shift n (shift m x) = shift (n+m) x := by
  simp [shift,atPt,add_assoc]
lemma shift_zero (x : Line) : shift 0 x = x := by
  simp [shift,atPt]

def lifts : Subgroup (Equiv.Perm Line) where
  carrier := {g | StrictMono g ∧ ∀ n x, g (shift n x) = shift n (g x)}
  one_mem' := ⟨strictMono_id,fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := ⟨hx.1.comp hy.1,fun n a => by
    change x (y (shift n a)) = shift n (x (y a))
    rw [hy.2,hx.2]⟩
  inv_mem' {x} hx := by
    constructor
    · intro a b h
      exact hx.1.lt_iff_lt.mp (by simpa)
    intro n a
    apply x.injective
    rw [hx.2]; simp

abbrev Lift := ↥lifts

def run (g : Lift) (x : Line) : Line := g.val x

lemma mono (g : Lift) : StrictMono (run g) := g.property.1
lemma commutes (g : Lift) (n : ℤ) (x : Line) : run g (shift n x) = shift n (run g x) :=
  g.property.2 _ _
lemma run_ext {g h : Lift} (he : ∀ n x, run g (atPt n x) = run h (atPt n x)) : g = h :=
  Subtype.ext (Equiv.ext (fun x => he (ofLex x).1 (ofLex x).2))
@[simp] lemma run_mul (g h : Lift) (x : Line) : run (g*h) x = run g (run h x) := rfl
@[simp] lemma run_one (x : Line) : run 1 x = x := rfl

def make (f : Line → Line) (hf : StrictMono f) (hs : Function.Surjective f)
    (hc : ∀ n x, f (shift n x) = shift n (f x)) : Lift :=
  ⟨Equiv.ofBijective f ⟨hf.injective,hs⟩,hf,hc⟩

def z (n : ℤ) : Lift := make (shift n) (by
    intro x y he
    rw [Prod.Lex.lt_iff] at he ⊢
    simpa [shift,atPt] using he)
  (fun x => ⟨shift (-n) x,by rw [shift_shift,add_neg_cancel,shift_zero]⟩)
  (by intro m x; rw [shift_shift,shift_shift,add_comm])

@[simp] lemma run_z (n : ℤ) (x : Line) : run (z n) x = shift n x := rfl
lemma z_sum (n m : ℤ) : z n * z m = z (n+m) := run_ext fun _ _ => shift_shift n m _
lemma z_zero : z 0 = 1 := run_ext fun _ _ => shift_zero _
lemma z_inv (n : ℤ) : (z n)⁻¹ = z (-n) :=
  inv_eq_of_mul_eq_one_right (by rw [z_sum,add_neg_cancel,z_zero])
lemma central (g : Lift) (n : ℤ) : g*z n = z n*g := run_ext fun _ _ => commutes _ _ _

def turn : Lift := make flip flip_strict
  (fun x => ⟨flip (shift (-1) x),by rw [flip_square,shift_shift,add_neg_cancel,shift_zero]⟩)
  (by
    intro n
    apply points; intro m x
    rw [shift_at,flip_at,flip_at]
    induction x using WithBot.recBotCoe with
    | bot => rw [w_bot,w_bot,shift_at]
    | coe x =>
      rcases lt_trichotomy x 0 with h|h|h
      · rw [w_neg _ h,w_neg _ h,shift_at]
      · subst x; rw [w_zero,w_zero,shift_at,add_assoc]
      rw [w_pos _ h,w_pos _ h,shift_at,add_assoc])

lemma run_turn (n : ℤ) (x : Pt) : run turn (atPt n x) = w n x := rfl
lemma turn_turn : turn*turn = z 1 := run_ext fun _ _ => flip_square _

end ProfiniteFibres.Euler
