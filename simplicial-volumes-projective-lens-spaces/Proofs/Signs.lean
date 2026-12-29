module

public import Proofs.Classify

@[expose] public section
namespace CyclicBar
variable {m : ℕ} [NeZero m] {a b c u v w r s t x y z : ZMod m}

def odd (p : R) : Prop := p = 1 ∨ p = 3

def signed (f : ZMod m → ZMod m → R) (a b c : ZMod m) :=
  f b c - f (a+b) c + f a (b+c) - f a b

def select (i j : F) (f : ZMod m → ZMod m → R) (a b : ZMod m) :=
  if bit a = i ∧ bit b = j then f a b else 0

def Liftable (a b c u v w r s t : ZMod m) :=
  ∃ (p q d : R) (x y z : ZMod m), odd p ∧ odd q ∧ odd d ∧
  ∀ f : ZMod m → ZMod m → R,
    p*signed f a b c + q*signed f u v w + d*signed f r s t + 2*signed f x y z = 0

omit [NeZero m] in
theorem Liftable.swap (h : Liftable a b c u v w r s t) : Liftable u v w a b c r s t := by
  obtain ⟨p,q,d,x,y,z,hp,hq,hd,k⟩ := h
  exact ⟨q,p,d,x,y,z,hq,hp,hd,fun f => by specialize k f; grind⟩

omit [NeZero m] in
theorem Liftable.tail (h : Liftable a b c u v w r s t) : Liftable a b c r s t u v w := by
  obtain ⟨p,q,d,x,y,z,hp,hq,hd,k⟩ := h
  exact ⟨p,d,q,x,y,z,hp,hd,hq,fun f => by specialize k f; grind⟩

theorem signs (hm : 2 ∣ m) (h : Matches a b c u v w r s t)
    (p q d : R) (f : ZMod m → ZMod m → R) :
    let E := fun i j => p*signed (select i j f) a b c + q*signed (select i j f) u v w +
      d*signed (select i j f) r s t
    E 0 0 = 0 ∧
    E 0 1 = p*f b c + q*f b (c+b) + d*(f b (s+b) - f b s) ∧
    E 1 0 = -(p*f a b + q*f (a+b) b) + d*(f s b - f (b+s) b) ∧
    E 1 1 = (p-q)*(f a (b+c) - f (a+b) c) := by
  obtain ⟨ha,hb,hc,hs,_,hbb,U,V,W,I,T,_,_⟩ := h
  subst u v w r t
  have e : a+b+b = a := by grind
  have j : b+(c+b) = c := by grind
  simp [signed, select, e,j, bit_add hm, ha,hb,hc,hs]
  all_goals grind

theorem missing11 (hm : 2 ∣ m) (h : Matches a b c u v w r s t)
    (p q d : R) (x y z : ZMod m)
    (H : ∀ f : ZMod m → ZMod m → R,
      p*signed f a b c + q*signed f u v w + d*signed f r s t + 2*signed f x y z = 0) :
    ∀ f : ZMod m → ZMod m → R,
    (p-q)*(f a (b+c) - f (a+b) c) + 2*signed (select 1 1 f) x y z = 0 := by
  intro f
  rw [← (signs hm h p q d f).2.2.2]
  exact H _

theorem equal_coeff (hm : 2 ∣ m) (h : Matches a b c u v w r s t)
    (p q d : R) (x y z : ZMod m) (hp : odd p) (hq : odd q)
    (H : ∀ f : ZMod m → ZMod m → R,
      p*signed f a b c + q*signed f u v w + d*signed f r s t + 2*signed f x y z = 0) :
    p = q := by
  by_contra n
  unfold odd at hp hq
  let f : ZMod m → ZMod m → R := fun i _ => if a = i then 1 else 0
  have eq := missing11 hm h p q d x y z H f
  have nb : a ≠ a+b := by have := h.2.2.2.2.1; grind
  change (p-q)*((if a = a then 1 else 0) - (if a = a+b then 1 else 0)) +
    2*signed (select 1 1 f) x y z = 0 at eq
  simp [nb] at eq
  let g : ZMod m → ZMod m → R := fun _ _ => 1
  have h00 := H (select 0 0 g)
  have h01 := H (select 0 1 g)
  have h10 := H (select 1 0 g)
  simp only [(signs hm h p q d g).1] at h00
  simp only [(signs hm h p q d g).2.1] at h01
  simp only [(signs hm h p q d g).2.2.1] at h10
  have pq : p+q=0 := by rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | contradiction | decide
  have r1 : (2:R) ≠ 0 := by decide
  have r2 : - (2:R) ≠ 0 := by decide
  have nq := sub_ne_zero.mpr n
  rcases choice_bit (bit x) with hx|hx <;>
    rcases choice_bit (bit y) with hy|hy <;>
    rcases choice_bit (bit z) with hz|hz <;>
    simp [signed,select,g,bit_add hm,hx,hy,hz,CharTwo.add_self_eq_zero,pq,r1,r2,nq] at eq h00 h01 h10

end CyclicBar
