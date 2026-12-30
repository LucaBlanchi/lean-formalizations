module
public import Proofs.Shift.Paint

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

abbrev F₂ := ZMod 2
def bit (f : Colour) (v : Plane) : F₂ := sign f v
def Tail (f : Colour) (u : Bits) : Prop :=
  ∀ v, 4 < gcd v → (sign f v = 1 ∨ sign f v = -1) ∧ u (gcd v) = true ∨
    sign f v = 0 ∧ u (gcd v) ≠ true

lemma Tail.value {f : Colour} {u : Bits} (hf : Tail f u)
    (v : Plane) (h : 4 < gcd v) : bit f v = if u (gcd v) then 1 else 0 := by
  rcases hf v h with ⟨e|e,k⟩|⟨e,k⟩ <;> simp [bit,e,k,CharTwo.neg_eq]

lemma scan_sum (g : Colour) (v : Plane) (c : Record) :
    (scan g v c : F₂) = ∑ w ∈ c.support, (c w : F₂) * bit g (v+w) := by
  simp [scan,weigh,Finsupp.liftAddHom_apply,Finsupp.sum,bit,zmultiplesHom_apply]

namespace Span
variable {C : Span} {f g : Colour} {u : Bits}

lemma inj (C : Span) : Injective C.A := by
  intro x y he
  have h := congrArg C.B he
  rw [C.ba,C.ba] at h
  exact nsmul_right_injective (Nat.mul_pos C.pos C.pos).ne' h

def Matches (C : Span) (f g : Colour) (v w : Plane) : Prop :=
  ∃ c : Record, ∀ t : Plane,
    bit f (C.k • t+v) + bit f (C.k • t+w) = (scan g (C.A t) c : F₂)

lemma extract (hu : Rich u) (hf : Tail f u) (hg : Tail g u)
    {v w : Plane} {c : Record} (h : ∀ t : Plane,
      bit f (C.k • t+v) + bit f (C.k • t+w) = (scan g (C.A t) c : F₂)) (z : Plane) :
    (if C.A v = z then 1 else 0 : F₂) + (if C.A w = z then 1 else 0) =
      ∑ i ∈ c.support, if C.k • i = z then (c i : F₂) else 0 := by
  obtain ⟨t,he,hd⟩ := hu.split C {v,w} c.support z
  have h₁ := he v (by simp)
  have h₂ := he w (by simp)
  have e := h t
  simp only [hf.value _ h₁.1,hf.value _ h₂.1,h₁.2,h₂.2,scan_sum] at e
  rw [e]
  apply sum_congr rfl
  intro i hi
  have hi' := hd _ hi
  simp only [hg.value _ hi'.1,hi'.2,mul_ite,mul_one,mul_zero]

lemma Matches.image (hu : Rich u) (hf : Tail f u) (hg : Tail g u)
    {v w : Plane} (h : C.Matches f g v w) (hne : v ≠ w) : ∃ t, C.A v = C.k • t := by
  obtain ⟨c,hc⟩ := h
  have e := extract hu hf hg hc (C.A v)
  rw [ite_eq_left rfl,ite_eq_right (C.inj.ne hne.symm),add_zero] at e
  by_contra! h
  simp only [ite_eq_right ((h _).symm),sum_const_zero] at e
  exact one_ne_zero e

lemma Matches.identity (hu : Rich u) (hf : Tail f u) (hg : Tail g u)
    {v w x y : Plane} (h : C.Matches f g v w)
    (hx : C.A v = C.k • x) (hy : C.A w = C.k • y) :
    bit f v + bit f w = bit g x + bit g y := by
  obtain ⟨c,hc⟩ := h
  have eq (z : Plane) : (c z : F₂) = (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
    have e := extract hu hf hg hc (C.k • z)
    simp only [hx,hy,show ∀ l r : Plane, C.k • l = C.k • r ↔ l = r from
      fun _ _ => (nsmul_right_injective C.pos.ne').eq_iff, sum_ite_eq'] at e
    simp only [@eq_comm Plane] at e ⊢
    rw [e]
    split
    · rfl
    rename_i hn
    simp [Finsupp.notMem_support_iff.mp hn]
  have e := hc 0
  simp only [smul_zero,map_zero,zero_add,scan_sum] at e
  rw [e]
  let S := insert x (insert y c.support)
  rw [sum_subset (s₂:=S) (by intro i h; simp [S,h]) (by
    intro i _ h; simp [Finsupp.notMem_support_iff.mp h])]
  simp only [eq,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,sum_ite_eq']
  simp [S]

end Span

end FiniteResidual.Shift
