module

public import Proofs.Cap

@[expose] public section
namespace CyclicBar
variable {G : Type*} [Add G]

theorem Coclosed.cup {n : ℕ} {f : Word G → F} (hf : Coclosed n f)
    {c : G → G → F} (h : TwoClosed c) : Coclosed (n+2) (prepend c f) := by
  intro w hw
  rcases w with _|⟨a,_|⟨b,_|⟨d,w⟩⟩⟩ <;> simp at hw
  rw [delta_prepend _ _ _ _ _ h,hf (d::w) (by simp [hw]),mul_zero]

theorem slice_step {n t : ℕ} {f : Word G → F} (hf : Coclosed n f)
    {c : G → G → F} (h : TwoClosed c)
    (lower : ∀ z : Chain G, Uniform z n → Cycle z → eval z f = 1 → t ≤ z.length)
    (z : Chain G) (u : Uniform z (n+2)) (hz : Cycle z) (v : eval z (prepend c f) = 1) :
    2*t ≤ z.length := by
  rw [← eval_cut] at v
  have v' := (pair_transfer hz u c hf).trans v
  have a := lower _ (uniform_cut _ u) (cycle_cut hz u h) v
  have b := lower _ (uniform_cut _ u) (cycle_cut hz u h.other) v'
  have := cut_size c u
  omega

variable {m : ℕ} [NeZero m]

theorem odd_closed (hm : 2 ∣ m) (k : ℕ) :
    Coclosed (2*k+1) (oddTest (m:=m) k) := by
  induction k with
  | zero =>
    intro w h
    rcases w with _|⟨a,_|⟨b,_|⟨d,w⟩⟩⟩ <;> simp at h
    simp [oddTest,delta,rest,letter,bit_add hm]
    grind
  | succ k h =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,oddTest]
    exact h.cup carry_cocycle

theorem even_closed (k : ℕ) : Coclosed (2*k) (evenTest (m:=m) k) := by
  induction k with
  | zero =>
    intro w h
    rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp at h
    simp [evenTest,delta,rest,CharTwo.add_self_eq_zero]
  | succ k h =>
    rw [show 2*(k+1)=2*k+2 by omega,evenTest]
    exact h.cup carry_cocycle

theorem odd_coarse (hm : 2 ∣ m) (k : ℕ) (z : Chain (ZMod m))
    (u : Uniform z (2*k+1)) (hz : Cycle z) (v : eval z (oddTest k) = 1) :
    2^k ≤ z.length := by
  induction k generalizing z with
  | zero => cases z <;> simp_all
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega] at u
    rw [pow_succ']
    exact slice_step (odd_closed hm k) carry_cocycle ih z u hz v

theorem even_coarse (k : ℕ) (z : Chain (ZMod m)) (u : Uniform z (2*k))
    (hz : Cycle z) (v : eval z (evenTest k) = 1) :
    2^k ≤ z.length := by
  induction k generalizing z with
  | zero => cases z <;> simp_all
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega] at u
    rw [pow_succ']
    exact slice_step (even_closed k) carry_cocycle ih z u hz v

end CyclicBar
