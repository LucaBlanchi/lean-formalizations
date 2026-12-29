module

public import Proofs.Exact

@[expose] public section
namespace CyclicBar

variable {m : ℕ} {a b c u v w r s t : ZMod m}

structure Valid (a b c u v w r s t : ZMod m) : Prop where
  faces : ∀ f : ZMod m → ZMod m → F, test f a b c + test f u v w + test f r s t = 0
  left : bit a * carry b c + bit u * carry v w + bit r * carry s t = 1
  right : carry a b * bit c + carry u v * bit w + carry r s * bit t = 1
  ends : bit a + bit u + bit r = 0 ∧ bit c + bit w + bit t = 0
  cube : bit a * bit b * bit c + bit u * bit v * bit w + bit r * bit s * bit t = 0

theorem Valid.swap (h : Valid a b c u v w r s t) : Valid u v w a b c r s t := by
  obtain ⟨p,q,z,h,l⟩ := h
  constructor
  · intro f; specialize p f; grind
  all_goals grind

theorem Valid.tail (h : Valid a b c u v w r s t) : Valid a b c r s t u v w := by
  obtain ⟨p,q,z,h,l⟩ := h
  constructor
  · intro f; specialize p f; grind
  all_goals grind

theorem carry_symm (x y : ZMod m) : carry x y = carry y x := by simp [carry,add_comm]

theorem Valid.rev (h : Valid a b c u v w r s t) : Valid c b a w v u t s r := by
  obtain ⟨p,q,z,h,l⟩ := h
  constructor
  · intro f; specialize p (fun i j => f j i)
    simp only [test,add_comm c b,add_comm b a,add_comm w v,add_comm v u,
      add_comm t s,add_comm s r] at p ⊢
    grind
  · rw [carry_symm b a,carry_symm v u,carry_symm s r]; grind
  · rw [carry_symm c b,carry_symm w v,carry_symm t s]; grind
  all_goals grind

theorem mkValid [NeZero m] (hm : 4 ∣ m) (hz : Cycle [[a,b,c],[u,v,w],[r,s,t]])
    (e : eval [[a,b,c],[u,v,w],[r,s,t]] (oddTest 1) = 1) : Valid a b c u v w r s t := by
  have he : 2 ∣ m := by omega
  have h (f : ZMod m → ZMod m → F) : test f a b c + test f u v w + test f r s t = 0 := by
    have d := hz (two f)
    change test f a b c + (test f u v w + (test f r s t + 0)) = 0 at d
    grind
  simp only [eval_cons,eval_nil,oddTest,prepend,letter] at e
  refine ⟨h,?_,by grind,?_,?_⟩
  · have x := h (fun i j => carry i j * bit (i+j))
    simp only [move he] at x
    grind
  · have x := h (fun i _ => bit i)
    have y := h (fun _ j => bit j)
    simp only [test,bit_add he] at x y
    grind
  · simpa only [cube hm] using h (fun i j => second i * bit j)

theorem four {x y : ZMod m}
    (h : ∀ f : ZMod m → ZMod m → F, f a b + f c u + f v w + f x y = 0) :
    (a = c ∧ b = u ∧ v = x ∧ w = y) ∨ (a = v ∧ b = w ∧ c = x ∧ u = y) ∨
    (a = x ∧ b = y ∧ c = v ∧ u = w) := by
  have ha := h (fun i j => if a = i ∧ b = j then 1 else 0)
  by_cases e : a = c ∧ b = u
  · left; exact ⟨e.1,e.2,test_ext fun f => by specialize h f; grind⟩
  by_cases g : a = v ∧ b = w
  · right; left; exact ⟨g.1,g.2,test_ext fun f => by specialize h f; grind⟩
  have d : a = x ∧ b = y := by by_contra v; simp [e,g,v] at ha
  right; right; exact ⟨d.1,d.2,test_ext fun f => by specialize h f; grind⟩

theorem odd4 [NeZero m] (hm : 8 ∣ m) (p : bit a = 1) : a+a+(a+a) ≠ 0 := by
  intro h
  have b : 2 ∣ a.val := by
    have c := (ZMod.natCast_eq_zero_iff (a.val+a.val+(a.val+a.val)) m).mp
      (by simp only [Nat.cast_add,ZMod.natCast_zmod_val]; exact h)
    have := dvd_trans hm c
    omega
  rw [bit,(ZMod.natCast_eq_zero_iff _ _).mpr b] at p
  contradiction

theorem carry_zero [NeZero m] (x : ZMod m) : carry x 0 = 0 ∧ carry 0 x = 0 := by
  simp [carry,not_le.mpr x.val_lt]

end CyclicBar
