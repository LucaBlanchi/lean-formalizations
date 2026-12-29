module

public import Proofs.One

@[expose] public section
namespace CyclicBar
variable {m : ℕ} [NeZero m] {a b c u v w r s t : ZMod m}

theorem case000 (hm : 2 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hb : bit b = bit v) (hc : bit c = 1)
    (hu : bit u = 1) (hw : bit w = 1) (hr : bit r = 0)
    (hs : bit s = 0) (ht : bit t = 0) : False := by
  have he (f : ZMod m → ZMod m → F) :
      test (only f 0 1) a b c = test (only f 0 1) u v w ∧
      test (only f 1 0) a b c = test (only f 1 0) u v w := by
    have d := h.faces (only f 0 1)
    have e := h.faces (only f 1 0)
    have i : test (only f 0 1) r s t = 0 := by simp [test, only,bit_add hm,hr,hs,ht]
    have j : test (only f 1 0) r s t = 0 := by simp [test, only,bit_add hm,hr,hs,ht]
    grind
  have := h.right
  rcases choice_bit (bit v) with hv|hv
  · have l : b = v ∧ c = w := test_ext fun f => by
      rw [← (even_faces hm _ _ _ ha (hb.trans hv) hc f).1, ← (even_faces hm _ _ _ hu hv hw f).1]
      exact (he f).1
    have j : a = u ∧ b = v := test_ext fun f => by
      rw [← (even_faces hm _ _ _ ha (hb.trans hv) hc f).2, ← (even_faces hm _ _ _ hu hv hw f).2]
      exact (he f).2
    grind
  · have l : a+b = u+v ∧ c = w := test_ext fun f => by
      rw [← (odd_faces hm _ _ _ ha (hb.trans hv) hc f).1, ← (odd_faces hm _ _ _ hu hv hw f).1]
      exact (he f).1
    have j : a = u ∧ b+c = v+w := test_ext fun f => by
      rw [← (odd_faces hm _ _ _ ha (hb.trans hv) hc f).2, ← (odd_faces hm _ _ _ hu hv hw f).2]
      exact (he f).2
    grind

theorem case111 (hm : 8 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hb : bit b = 1) (hc : bit c = 1)
    (hu : bit u = 1) (hv : bit v = 1) (hw : bit w = 1)
    (hr : bit r = 0) (hs : bit s = 1) (ht : bit t = 0) : False := by
  have he : 2 ∣ m := by omega
  have e01 : ∀ f : ZMod m → ZMod m → F, f (a+b) c + f (u+v) w + f r (s+t) + f r s = 0 := by
    intro f
    have d := h.faces (only f 0 1)
    simp [test, only, bit_add he, ha,hb,hc,hu,hv,hw,hr,hs,ht,CharTwo.add_self_eq_zero] at d
    grind
  have e10 : ∀ f : ZMod m → ZMod m → F, f a (b+c) + f u (v+w) + f s t + f (r+s) t = 0 := by
    intro f
    have d := h.faces (only f 1 0)
    simp [test, only, bit_add he, ha,hb,hc,hu,hv,hw,hr,hs,ht,CharTwo.add_self_eq_zero] at d
    grind
  have e11 : ∀ f : ZMod m → ZMod m → F, f b c + f a b + f v w + f u v = 0 := by
    intro f
    have d := h.faces (only f 1 1)
    simp [test, only, bit_add he, ha,hb,hc,hu,hv,hw,hr,hs,ht,CharTwo.add_self_eq_zero] at d
    grind
  have m1 := four e01
  have m2 := four e10
  have m3 := four e11
  have p := odd4 hm ha
  have q := odd4 hm hu
  have v' := h.right
  rcases m3 with k|k|k <;> grind

def Matches (a b c u v w r s t : ZMod m) :=
  bit a = 1 ∧ bit b = 0 ∧ bit c = 1 ∧ bit s = 1 ∧
  b ≠ 0 ∧ b+b = 0 ∧ u = a+b ∧ v = b ∧ w = c+b ∧ r = b ∧ t = b ∧
  (s = a ∨ s = a+b) ∧ (s = c ∨ s = c+b)

theorem case101 (hm : 2 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hb : bit b = 0) (hc : bit c = 1)
    (hu : bit u = 1) (hv : bit v = 0) (hw : bit w = 1)
    (hr : bit r = 0) (hs : bit s = 1) (ht : bit t = 0) :
    Matches a b c u v w r s t := by
  have e01 : ∀ f : ZMod m → ZMod m → F, f b c + f v w + f r (s+t) + f r s = 0 := by
    intro f
    have d := h.faces (only f 0 1)
    simp [test, only, bit_add hm, ha,hb,hc,hu,hv,hw,hr,hs,ht,CharTwo.add_self_eq_zero] at d
    grind
  have e10 : ∀ f : ZMod m → ZMod m → F, f a b + f u v + f s t + f (r+s) t = 0 := by
    intro f
    have d := h.faces (only f 1 0)
    simp [test, only, bit_add hm, ha,hb,hc,hu,hv,hw,hr,hs,ht,CharTwo.add_self_eq_zero] at d
    grind
  have e11 : ∀ f : ZMod m → ZMod m → F, f (a+b) c + f a (b+c) + f (u+v) w + f u (v+w) = 0 := by
    intro f
    have d := h.faces (only f 1 1)
    simp [test, only, bit_add hm, ha,hb,hc,hu,hv,hw,hr,hs,ht,CharTwo.add_self_eq_zero] at d
    grind
  have m1 := four e01
  have m2 := four e10
  have m3 := four e11
  have d1 := carry_zero a
  have d2 := carry_zero u
  have v' := h.right
  unfold Matches
  rcases m3 with k|k|k <;> grind

end CyclicBar
