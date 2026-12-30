module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.Finiteness

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Gate
variable {G U : Type} [Group G] [Group U] (J : Subgroup G) (f : U →* G)

def orbit : Setoid G where
  r x y := ∃ u, x = f u * y
  iseqv := ⟨fun _ => ⟨1,by simp⟩,
    by rintro x y ⟨u,h⟩; exact ⟨u⁻¹,by rw [h,map_inv,inv_mul_cancel_left]⟩,
    by rintro x y z ⟨u,h⟩ ⟨v,k⟩; exact ⟨u*v,by rw [h,k,map_mul,mul_assoc]⟩⟩

abbrev O := Quotient (orbit f)
abbrev Index := O f × Bool × ℕ
abbrev State (G : Type) := G × Bool × ℕ

def good (i : O f) := ∃ x ∈ J, Quotient.mk (orbit f) x = i

lemma rep_exists (i : O f) : ∃ x, Quotient.mk (orbit f) x = i ∧ (good J f i → x ∈ J) := by
  by_cases h : good J f i
  · obtain ⟨x,hx,h⟩ := h
    exact ⟨x,h,fun _ => hx⟩
  exact ⟨i.out,i.out_eq,fun hh => False.elim (h hh)⟩

def rep (i : O f) := (rep_exists J f i).choose
lemma rep_mk (i : O f) : Quotient.mk (orbit f) (rep J f i) = i := (rep_exists J f i).choose_spec.1

def marked (x : State G) := x.1 ∈ J ∧ x.2.1 = true
def color (i : Index f) := decide (good J f i.1) && i.2.1

def pack (p : U × Index f) : State G := (f p.1 * rep J f p.2.1,p.2.2)

lemma orbit_pack (p : U × Index f) :
    Quotient.mk (orbit f) (pack J f p).1 = p.2.1 :=
  (Quotient.sound (s := orbit f) (a := (pack J f p).1) (b := rep J f p.2.1) ⟨p.1,rfl⟩).trans
    (rep_mk J f _)

lemma pack_bij (hf : Function.Injective f) : Function.Bijective (pack J f) := by
  constructor
  · rintro ⟨u,i,t⟩ ⟨v,j,s⟩ h
    have e : i = j := (orbit_pack J f (u,i,t)).symm.trans
      ((congrArg (fun x : State G => Quotient.mk (orbit f) x.1) h).trans (orbit_pack J f (v,j,s)))
    subst j
    exact Prod.ext (hf (mul_right_cancel (congrArg Prod.fst h))) (Prod.ext rfl (show t = s from congrArg (fun x : State G => x.2) h))
  rintro ⟨x,t⟩
  let i := Quotient.mk (orbit f) x
  obtain ⟨u,hu⟩ : ∃ u, x = f u * rep J f i := Quotient.exact (rep_mk J f i).symm
  exact ⟨(u,i,t),Prod.ext hu.symm rfl⟩

lemma pack_mark (u : U) (i : Index f) :
    marked J (pack J f (u,i)) ↔ f u ∈ J ∧ color J f i = true := by
  simp only [color,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,ht⟩
    have hg : good J f i.1 := ⟨_,h,orbit_pack J f _⟩
    exact ⟨(J.mul_mem_cancel_right ((rep_exists J f i.1).choose_spec.2 hg)).mp h,hg,ht⟩
  rintro ⟨h,hg,ht⟩
  exact ⟨J.mul_mem h ((rep_exists J f _).choose_spec.2 hg),ht⟩

def enumerable (b : Bool) [Countable G] : {i // color J f i = b} ≃ ℕ := by
  let i := Quotient.mk (orbit f) 1
  have hg : good J f i := ⟨1,J.one_mem,rfl⟩
  let j (k : ℕ) : {i // color J f i = b} := ⟨(i,b,k),by simp [color,hg]⟩
  have : Infinite {i // color J f i = b} := Infinite.of_injective j
    (fun _ _ h => congrArg (fun i => i.val.2.2) h)
  have : Countable (O f) := (show Function.Surjective (Quotient.mk (orbit f)) from
    fun x => ⟨x.out,x.out_eq⟩).countable
  let _ := Encodable.ofCountable {i // color J f i = b}
  let _ := Denumerable.ofEncodableOfInfinite {i // color J f i = b}
  exact Denumerable.eqv _

end Gate

end ProfiniteFibres.Machine
