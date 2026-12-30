module
public import Proofs.Shift.Match

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

namespace Span
variable {C : Span} {f g : Colour} {u : Bits}

def Knows (C : Span) (f g : Colour) : Prop :=
  ∀ v h : Plane, C.Matches f g v (v+C.k • h+C.k • h)

lemma Knows.divides (h : C.Knows f g) (hu : Rich u) (hf : Tail f u) (hg : Tail g u)
    (v : Plane) : ∃ t, C.A v = C.k • t := by
  apply (h v e₁).image hu hf hg
  have := C.pos
  intro he
  have H := congrArg Prod.fst he
  simp [e₁] at H
  omega

lemma normalize (C : Span) (h : ∀ v, ∃ t, C.A v = C.k • t)
    (h' : ∀ v, ∃ t, C.B v = C.k • t) :
    ∃ L : Plane ≃+ Plane, ∀ v, C.A v = C.k • L v := by
  choose L hL using h
  choose R hR using h'
  have hinj := nsmul_right_injective (M:=Plane) (Nat.mul_pos C.pos C.pos).ne'
  have hr (v : Plane) : L (R v) = v := by
    apply hinj
    dsimp only
    rw [mul_smul,← hL,← map_nsmul,← hR,C.ab]
  have hl (v : Plane) : R (L v) = v := by
    apply hinj
    dsimp only
    rw [mul_smul,← hR,← map_nsmul,← hL,C.ba]
  have hadd (x y : Plane) : L (x+y) = L x + L y := by
    apply nsmul_right_injective C.pos.ne'
    dsimp only
    rw [smul_add,← hL,← hL,← hL,map_add]
  exact ⟨⟨⟨L,R,hl,hr⟩,hadd⟩,hL⟩

lemma high (C : Span) (v : Plane) :
    ∃ h : Plane, 4 < gcd (v+C.k • h+C.k • h) := by
  let T : Span := ⟨C.k+C.k, by have := C.pos; omega,
    (C.k+C.k) • AddMonoidHom.id _,(C.k+C.k) • AddMonoidHom.id _,
    fun x => by simp [mul_smul],fun x => by simp [mul_smul]⟩
  obtain ⟨x,h,_⟩ := T.assign {(false,v)} 4
  have H := h (false,v) (by simp)
  change 4 < gcd ((C.k+C.k) • x+v) at H
  rw [add_smul,add_comm _ v,← add_assoc] at H
  exact ⟨x,H⟩

theorem recover (hu : Rich u) (hf : Tail f u) (hg : Tail g u)
    (h : C.Knows f g) (h' : C.flip.Knows g f) :
    ∃ L : Plane ≃+ Plane, ∀ v, bit f v = bit g (L v) := by
  obtain ⟨L,hL⟩ := C.normalize (h.divides hu hf hg) (h'.divides hu hg hf)
  refine ⟨L,fun v => ?_⟩
  obtain ⟨t,ht⟩ := C.high v
  let w := v+C.k • t+C.k • t
  have hw : 4 < gcd (L w) := by rwa [gcd_auto]
  have he := (h v t).identity hu hf hg (hL v) (hL w)
  rw [hg.value _ hw,gcd_auto,hf.value _ ht] at he
  exact add_right_cancel he

end Span

end FiniteResidual.Shift
