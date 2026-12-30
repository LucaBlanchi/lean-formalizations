module

public import Proofs.Geo.Powers

/-! Mixed pairs cancel when the carry is evaluated on a shuffle. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G L K : Type}

lemma duo_factor (a b : G) (f : Test G) (q : ℤ) (w : Word G) :
    duo a b (fun v => q * f v) w = q * duo a b f w := by
  let B := (Batch.point f).scale q
  have t := duo_batch a b B (fun g => g) w
  simpa only [B,Batch.apply_scale,Batch.apply_point] using t

lemma duo_two (a b x y : G) (f : Test G) (t : ∀ z, f (a::x::z) = f (x::a::z))
    (w : Word G) :
    duo a b f (x::y::w) = f (a::b::x::y::w) + duo a b (pre y (pre x f)) w := by
  have e : pre x (pre a f) = pre a (pre x f) := funext t
  rw [duo,ins,duo,e]
  change f (a::b::x::y::w) - _ + _ = _
  ring

variable {r : ℕ}

def productTest (k : ℕ) : Test (ZMod r) := tests (fun _ : Fin k => false)

lemma product_step (k : ℕ) (a b : ZMod r) (w : Word (ZMod r)) :
    productTest (k+1) (a::b::w) = digit a b * productTest k w := by
  simp [productTest,tests,front,tile,Function.comp_def]

lemma product_swap (k : ℕ) (a b : ZMod r) (w : Word (ZMod r)) :
    productTest (k+1) (a::b::w) = productTest (k+1) (b::a::w) := by
  rw [product_step,product_step,show digit a b = digit b a by simp [digit,add_comm]]

lemma duo_test (k : ℕ) (a b : ZMod r) (w : Word (ZMod r)) (q : w.length = 2*k+1) :
    duo a b (productTest (k+1)) w = ((k:ℤ)+1)*digit a b*productTest k w := by
  induction k generalizing w with
  | zero =>
    rcases w with _|⟨x,_|⟨d,w⟩⟩ <;> simp at q
    rw [duo,ins,ins,duo]
    change productTest 1 (a::b::[x]) - productTest 1 (a::x::[b]) +
      productTest 1 (x::a::[b]) = _
    rw [product_swap 0 a x,sub_add_cancel,product_step,Nat.cast_zero,zero_add,one_mul]
  | succ k ih =>
    rcases w with _|⟨x,_|⟨y,w⟩⟩ <;> simp at q
    have e : pre y (pre x (productTest (k+1+1))) =
        fun z => (digit x y:ℤ) * productTest (k+1) z := funext fun _ => product_step _ _ _ _
    rw [duo_two _ _ _ _ _ (product_swap _ _ _),e,duo_factor,ih w (by omega),
      product_step,product_step,Nat.cast_succ]
    ring

variable (B : Batch (ZMod r × ZMod r))

def Once := B.apply (fun y => (digit y.1 y.2 : ℤ)) = 1

lemma shuffle_test (u : Once B) (k : ℕ) (w : Word (ZMod r)) (q : w.length = 2*k+1) :
    shuffle B (productTest (k+1)) w = ((k:ℤ)+1)*productTest k w := by
  unfold Once at u
  unfold shuffle
  simp only [duo_test _ _ _ _ q]
  calc
    _ = ((k:ℤ)+1)*productTest k w * B.apply (fun y => (digit y.1 y.2 : ℤ)) := by
      rw [←Batch.factor]
      congr 1
      funext y
      ring
    _ = _ := by rw [u,mul_one]

lemma detected_cycle (l : 1 < r) (u : Once B) (k : ℕ) :
    (cycleBatch B 1 k).apply (productTest k) = 1 := by
  induction k with
  | zero =>
    simp [cycle_apply,divided,ins,productTest,tests,-ZMod.natCast_val,ZMod.val_one'' l.ne']
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : (k:ℤ)+1 ≠ 0)
    rw [cycle_apply,←divided_full,shuffle_ins,←cycle_apply]
    have e := Batch.congr _ _ _ (cycle_degree B 1 k) (shuffle_test B u k)
    rw [e,Batch.factor,ih]

end CyclicBar.Geo
