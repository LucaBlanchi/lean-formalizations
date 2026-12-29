module

public import Proofs.Detector

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)] {p : ℕ}

namespace Beacon.Extension

variable {w : CoprodI.Word B} (b : Beacon p w)
variable {Q : Type} [Group Q] {i : ι} (e : Extension p b i Q)

lemma multiplier (g : CoprodI B) (x : b.X) :
    ∃ a : Q, ∀ z, e.action b g (x,z) = (b.α g x,a*z) := by
  induction g using CoprodI.induction_on generalizing x with
  | one => exact ⟨1,by simp⟩
  | of j g => exact ⟨e.shift b g x,fun z => e.action_of b g x z⟩
  | mul g h hg hh =>
    obtain ⟨a,ha⟩ := hg (b.α h x)
    obtain ⟨c,hc⟩ := hh x
    exact ⟨a*c, fun z => by simp [hc,ha,mul_assoc]⟩

lemma orders [Fact p.Prime] [Finite Q] : HasPOrders p (e.action b) := by
  intro g
  obtain ⟨n,hn⟩ := b.orders g
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp e.order
  refine ⟨n+m,?_⟩
  rw [← map_pow,pow_add,pow_mul,← hm]
  apply Equiv.ext
  rintro ⟨x,z⟩
  obtain ⟨a,ha⟩ := e.multiplier b (g^(p^n)) x
  rw [map_pow b.α,hn,Equiv.Perm.one_apply] at ha
  have he (j : ℕ) : e.action b ((g^(p^n))^j) (x,z) = (x,a^j*z) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih,ha,pow_succ',mul_assoc]
  rw [he,pow_card_eq_one',one_mul]; rfl

lemma dark (l : List (Sigma B)) (h : Quiet b.α b.start b.flag l) :
    e.action b (read l) (b.start,1) = (b.α (read l) b.start,1) ∧
    Quiet (e.action b) (b.start,1) (fun u => u.2 ≠ 1) l := by
  induction l with
  | nil => simp [read, Quiet]
  | cons g l ih =>
    rw [Quiet] at h
    obtain ⟨he,hq⟩ := ih h.2
    have hu : read (g::l) = CoprodI.of g.snd * read l := by simp [read]
    constructor
    · rw [hu,map_mul,map_mul,Equiv.Perm.mul_apply,he,e.action_of b,shift,ite_eq_right h.1,
        one_mul,Equiv.Perm.mul_apply]
    · rw [Quiet,he]; exact ⟨by simp,hq⟩

def append [Fact p.Prime] [Finite Q] {g : B i} (hg : g ≠ 1) (he : e.f g ≠ 1) :
    Beacon p (w.cons g e.next hg) where
  X := b.X × Q
  finite := by have := b.finite; infer_instance
  α := e.action b
  start := (b.start,1)
  flag y := y.2 ≠ 1
  orders := e.orders b
  last := by
    have h : e.action b w.prod (b.start,1) = (b.α w.prod b.start,1) :=
      (e.dark b _ b.quiet).1
    rw [CoprodI.Word.prod_cons, map_mul, Equiv.Perm.mul_apply,h,e.action_of b]
    simpa [shift,b.last,partialMap] using he
  quiet := by
    obtain ⟨h,hq⟩ := e.dark b _ b.quiet
    rw [CoprodI.Word.cons_toList, Quiet, h]
    exact ⟨by simp,hq⟩
  fixed := by
    intro j hj a y
    obtain ⟨x,z⟩ := y
    have hji : j ≠ i := by simpa [ne_comm] using hj
    rw [action_of]
    simp [shift,partialMap,hji]

end Beacon.Extension

lemma detect_word [Fact p.Prime] (h : ∀ i, Residual p (B i)) (w : CoprodI.Word B) :
    Nonempty (Beacon p w) := by
  induction w using CoprodI.Word.consRecOn with
  | empty => exact ⟨blank p B⟩
  | cons i g w h1 h2 ih =>
    obtain ⟨b⟩ := ih
    obtain ⟨N,hn,hN⟩ := h i g h2
    have := hn.1
    have := hn.finiteIndex
    let e : Beacon.Extension p b i (B i ⧸ N) := ⟨QuotientGroup.mk' N,h1,hn.quotient⟩
    exact ⟨e.append b h2 (fun he => hN ((QuotientGroup.eq_one_iff _).mp he))⟩

theorem residual_free [Fact p.Prime] (h : ∀ i, Residual p (B i)) :
    Residual p (CoprodI B) := by
  intro g hg
  let w : CoprodI.Word B := CoprodI.Word.equiv g
  have hw : w.prod = g := CoprodI.Word.equiv.symm_apply_apply g
  obtain ⟨b⟩ := detect_word h w
  have := b.finite
  refine ⟨_,kernel_basic b.orders,?_⟩
  intro he
  have hstart : b.flag b.start := by
    have hf := b.last
    rw [hw,MonoidHom.mem_ker.mp he,Equiv.Perm.one_apply] at hf
    exact hf
  have contradiction {l : List (Sigma B)} (hl : Quiet b.α b.start b.flag l) : l = [] := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Quiet] at hl
      have hh := hl.1
      rw [ih hl.2] at hh
      simp [read,hstart] at hh
  apply hg
  rw [← hw,CoprodI.Word.prod, contradiction b.quiet]
  rfl

end NonNormalTower
