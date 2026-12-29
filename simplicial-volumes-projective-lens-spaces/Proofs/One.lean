module

public import Proofs.Faces

@[expose] public section
namespace CyclicBar
variable {m : ℕ} [NeZero m] {a b c u v w r s t : ZMod m}

theorem case001 (hm : 2 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hb : bit b = 0) (hc : bit c = 1)
    (hu : bit u = 0) (hv : bit v = 0) (hw : bit w = 1)
    (hr : bit r = 1) (ht : bit t = 0) : False := by
  have e : ∀ f : ZMod m → ZMod m → F, f b c + f v w + f (u+v) w + f u (v+w) = 0 := by
    intro f
    have d := h.faces (only f 0 1)
    rcases choice_bit (bit s) with hs|hs <;>
      simp [test, only, bit_add hm, ha,hb,hc,hu,hv,hw,hr,hs,ht,
        CharTwo.add_self_eq_zero] at d <;> grind
  have u' := carry_zero u
  have v' := carry_zero v
  have a' := carry_zero a
  have ht' := h.right
  have he := four e
  grind

theorem case011 (hm : 8 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hb : bit b = 0) (hc : bit c = 1)
    (hu : bit u = 0) (hv : bit v = 1) (hw : bit w = 1)
    (hr : bit r = 1) (hs : bit s = 1) (ht : bit t = 0) : False := by
  have he : 2 ∣ m := by omega
  have m1 : b = u ∧ c = v := test_ext fun f => by
    have d := h.faces (only f 0 1)
    simp [test, only, bit_add he, ha,hb,hc,hu,hv,hw,hr,hs,ht,
        CharTwo.add_self_eq_zero] at d
    grind
  have m2 : a = s ∧ b = t := test_ext fun f => by
    have d := h.faces (only f 1 0)
    simp [test, only, bit_add he, ha,hb,hc,hu,hv,hw,hr,hs,ht,
        CharTwo.add_self_eq_zero] at d
    grind
  obtain ⟨rfl,rfl⟩ := m1
  obtain ⟨rfl,rfl⟩ := m2
  have m3 : b = c+w ∧ a+r = b := by
    have n : b = r+a ∧ c+w = b := test_ext fun f => by
      have d := h.faces (only f 0 0)
      simp [test, only, bit_add he, ha,hb,hc,hw,hr, CharTwo.add_self_eq_zero] at d
      grind
    grind
  have m4 (f : ZMod m → ZMod m → F) :
      f (a+b) c + f a (b+c) + f c w + f (b+c) w + f r (a+b) + f r a = 0 := by
    have d := h.faces (only f 1 1)
    simp [test, only, bit_add he, ha,hb,hc,hw,hr,CharTwo.add_self_eq_zero] at d
    grind
  have m5 : ∀ f : ZMod m → ZMod m → F,
      f (a+b) 0 + f a 0 + f c 0 + f (b+c) 0 = 0 := fun f => by
    specialize m4 (fun i _ => f i 0); grind
  have nb : b ≠ 0 := by
    have := carry_zero c
    have := carry_zero a
    have hl := h.left
    grind
  have ne : a ≠ c := by
    have := carry_symm b c
    have hl := h.left
    grind
  have m6 : a+b = c ∧ b+c = a := by have := four m5; grind
  have n4 := odd4 hm ha
  have d := m4 (fun i j => if c = i ∧ c = j then 1 else 0)
  have rw' : r ≠ c := by grind
  have cw' : c ≠ w := by grind
  simp [m6.1,m6.2,ne.symm,cw',Ne.symm rw'] at d

theorem one_both (hm : 8 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hc : bit c = 1) (hu : bit u = 0)
    (hw : bit w = 1) (hr : bit r = 1) (ht : bit t = 0) : False := by
  have hb : bit b = 0 := by have := h.cube; grind
  rcases choice_bit (bit v) with hv|hv
  · exact case001 (by omega) h ha hb hc hu hv hw hr ht
  rcases choice_bit (bit s) with hs|hs
  · exact case001 (by omega) h.rev.tail hc hb ha ht hs hr hw hu
  exact case011 hm h ha hb hc hu hv hw hr hs ht

end CyclicBar
