module

public import Proofs.Slice

@[expose] public section
namespace CyclicBar
variable {m : ℕ} [NeZero m]

def two (f : ZMod m → ZMod m → F) : Word (ZMod m) → F
  | a::b::_ => f a b
  | _ => 0

def test (f : ZMod m → ZMod m → F) (a b c : ZMod m) :=
  f b c + (f (a+b) c + (f a (b+c) + f a b))

omit [NeZero m] in
theorem same_test {a b c u v w : ZMod m} (hz : Cycle [[a,b,c],[u,v,w]])
    (f : ZMod m → ZMod m → F) :
    test f a b c = test f u v w := by
  have h := hz (two f)
  change test f a b c + (test f u v w + 0) = 0 at h
  grind

/-- An explicit homotopy interchanges carry and parity on a 3-cycle. -/
theorem move (hm : 2 ∣ m) (a b c : ZMod m) :
    test (fun i j => carry i j * bit (i+j)) a b c =
      carry a b * bit c + bit a * carry b c := by
  unfold test
  simp only [bit_add hm]
  have := carry_cocycle a b c
  grind

theorem cube (hm : 4 ∣ m) (a b c : ZMod m) :
    test (fun i j => second i * bit j) a b c = bit a * bit b * bit c := by
  unfold test
  simp only [bit_add (show 2∣m by omega)]
  have := second_add hm a b
  grind

theorem ends (hm : 4 ∣ m) (a b c u v w : ZMod m)
    (hz : Cycle [[a,b,c],[u,v,w]]) (val : eval [[a,b,c],[u,v,w]] (oddTest 1) = 1) :
    bit a = 1 ∧ bit c = 1 ∧ bit u = 1 ∧ bit w = 1 ∧ bit b = bit v := by
  have he : 2∣m := by omega
  have p := same_test hz (fun i _ => bit i)
  have q := same_test hz (fun _ j => bit j)
  have r := same_test hz (fun i j => carry i j * bit (i+j))
  have s := same_test hz (fun i j => second i * bit j)
  rw [move he,move he] at r
  rw [cube hm,cube hm] at s
  simp only [test,bit_add he] at p q
  simp only [eval_cons,eval_nil,oddTest,prepend,letter] at val
  have hp : bit a = bit u := by grind
  have hq : bit c = bit w := by grind
  have ha : bit a = 1 := by rcases choice_bit (bit a) with h|h <;> grind
  have hc : bit c = 1 := by rcases choice_bit (bit c) with h|h <;> grind
  exact ⟨ha,hc,hp.symm.trans ha,hq.symm.trans hc, by grind⟩

def only (f : ZMod m → ZMod m → F) (i j : F) (a b : ZMod m) : F :=
  if bit a = i ∧ bit b = j then f a b else 0

theorem even_faces (hm : 2 ∣ m) (a b c : ZMod m)
    (ha : bit a = 1) (hb : bit b = 0) (hc : bit c = 1)
    (f : ZMod m → ZMod m → F) :
    test (only f 0 1) a b c = f b c ∧ test (only f 1 0) a b c = f a b := by
  simp [test,only,bit_add hm,ha,hb,hc]

theorem odd_faces (hm : 2 ∣ m) (a b c : ZMod m)
    (ha : bit a = 1) (hb : bit b = 1) (hc : bit c = 1)
    (f : ZMod m → ZMod m → F) :
    test (only f 0 1) a b c = f (a+b) c ∧ test (only f 1 0) a b c = f a (b+c) := by
  simp [test,only,bit_add hm,ha,hb,hc,CharTwo.add_self_eq_zero]

omit [NeZero m] in
theorem test_ext {a b c d : ZMod m}
    (h : ∀ f : ZMod m → ZMod m → F, f a b = f c d) : a = c ∧ b = d := by
  have e := h (fun i j => if a = i ∧ b = j then 1 else 0)
  by_contra v
  simp [v] at e

theorem two_impossible (hm : 4 ∣ m) (a b c u v w : ZMod m)
    (hz : Cycle [[a,b,c],[u,v,w]]) (val : eval [[a,b,c],[u,v,w]] (oddTest 1) = 1) : False := by
  have he : 2 ∣ m := by omega
  obtain ⟨ha,hc,hu,hw,k⟩ := ends hm a b c u v w hz val
  have eq : a = u ∧ b = v ∧ c = w := by
    rcases choice_bit (bit b) with h|h
    · have l : b = v ∧ c = w := test_ext fun f => by
        rw [← (even_faces he _ _ _ ha h hc f).1,← (even_faces he _ _ _ hu (k.symm.trans h) hw f).1]
        exact same_test hz _
      have r : a = u ∧ b = v := test_ext fun f => by
        rw [← (even_faces he _ _ _ ha h hc f).2,← (even_faces he _ _ _ hu (k.symm.trans h) hw f).2]
        exact same_test hz _
      exact ⟨r.1,l⟩
    · have l : a+b = u+v ∧ c = w := test_ext fun f => by
        rw [← (odd_faces he _ _ _ ha h hc f).1,← (odd_faces he _ _ _ hu (k.symm.trans h) hw f).1]
        exact same_test hz _
      have r : a = u ∧ b+c = v+w := test_ext fun f => by
        rw [← (odd_faces he _ _ _ ha h hc f).2,← (odd_faces he _ _ _ hu (k.symm.trans h) hw f).2]
        exact same_test hz _
      exact ⟨r.1,add_left_cancel (r.1 ▸ l.1 : u+b = u+v),l.2⟩
  obtain ⟨rfl,rfl,rfl⟩ := eq
  simp [CharTwo.add_self_eq_zero] at val

theorem three (hm : 4 ∣ m) (z : Chain (ZMod m))
    (u : Uniform z 3) (hz : Cycle z) (v : eval z (oddTest 1) = 1) :
    3 ≤ z.length := by
  have h := odd_coarse (show 2∣m by omega) 1 z u hz v
  by_contra ht
  have el : z.length = 2 := by omega
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp el
  have h1 := u x (by simp)
  have h2 := u y (by simp)
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp h1
  obtain ⟨d,e,f,rfl⟩ := List.length_eq_three.mp h2
  exact two_impossible hm a b c d e f hz v

theorem lower (hm : 4 ∣ m) (k : ℕ) (z : Chain (ZMod m))
    (u : Uniform z (2*(k+1)+1)) (hz : Cycle z) (v : eval z (oddTest (k+1)) = 1) :
    3*2^k ≤ z.length := by
  induction k generalizing z with
  | zero => exact three hm z u hz v
  | succ k ih =>
    rw [show 2*(k+1+1)+1=2*(k+1)+1+2 by omega] at u
    rw [pow_succ',←mul_assoc,mul_comm 3 2,mul_assoc]
    exact slice_step (odd_closed (by omega) (k+1)) carry_cocycle ih z u hz v

end CyclicBar
