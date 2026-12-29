module

public import Proofs.Signs

@[expose] public section
namespace CyclicBar
variable {m : ℕ} [NeZero m] {a b c u v w r s t : ZMod m}

theorem obstruction (hm : 8 ∣ m) (h : Matches a b c u v w r s t)
    (l : Liftable a b c u v w r s t) : False := by
  obtain ⟨p,q,d,x,y,z,hp,hq,_,H⟩ := l
  have he : 2 ∣ m := by omega
  have e := equal_coeff he h p q d x y z hp hq H
  subst q
  let g : ZMod m → ZMod m → R := fun _ _ => 1
  have h01 := H (select 0 1 g)
  have h10 := H (select 1 0 g)
  simp only [(signs he h p p d g).2.1] at h01
  simp only [(signs he h p p d g).2.2.1] at h10
  have pp : p+p=2 := by rcases hp with rfl|rfl <;> decide
  have r1 : (2:R) ≠ 0 := by decide
  have r2 : - (2:R) ≠ 0 := by decide
  have ends : bit x = 1 ∧ bit z = 1 := by
    rcases choice_bit (bit x) with hx|hx <;>
      rcases choice_bit (bit y) with hy|hy <;>
      rcases choice_bit (bit z) with hz|hz <;>
      simp [signed,select,g,bit_add he,hx,hy,hz,CharTwo.add_self_eq_zero,pp,r1,r2] at h01 h10 ⊢
  obtain ⟨hx,hz⟩ := ends
  have nb := h.2.2.2.2.1
  have bb := h.2.2.2.2.2.1
  let f : ZMod m → ZMod m → R := fun i _ => if b = i then 1 else 0
  have m1 := H (select 0 1 f)
  simp only [(signs he h p p d f).2.1] at m1
  let j : ZMod m → ZMod m → R := fun i _ => if x = i then 1 else 0
  have m2 := missing11 he h p p d x y z H j
  rcases choice_bit (bit y) with hy|hy
  · have eq : b = y := by
      by_contra v
      simp [signed,select,f,bit_add he,hx,hy,hz,pp,v,r1] at m1
    have ne : x ≠ x+y := by grind
    simp [signed,select,j,bit_add he,hx,hy,hz,ne,r1] at m2
  · have eq : b = x+y := by
      by_contra v
      simp [signed,select,f,bit_add he,hx,hy,hz,pp,v,r1,CharTwo.add_self_eq_zero] at m1
    have ne : x ≠ y := by have := odd4 hm hx; grind
    simp [signed,select,j,bit_add he,hx,hy,hz,ne,r1,CharTwo.add_self_eq_zero] at m2

theorem no_lift (hm : 8 ∣ m) (h : Valid a b c u v w r s t) :
    ¬ Liftable a b c u v w r s t := by
  intro l
  rcases classify hm h with k|k|k
  · exact obstruction hm k l
  · exact obstruction hm k l.tail
  · exact obstruction hm k l.swap.tail

end CyclicBar
