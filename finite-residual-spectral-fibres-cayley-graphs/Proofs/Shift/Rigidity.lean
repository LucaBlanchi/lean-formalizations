module
public import Proofs.Shift.Generator

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable {f g : Colour} {n k : ℕ} {W : Type} [Group W] {u : Bits}
namespace View
variable (U : View f n k W) (V : View g n k W)

lemma knows (C : Span) (hk : k = C.k) (hn : 2 ∣ n)
    (hu : Rich u) (hg : Tail g u)
    (h : ∀ t, ∀ x : W, U.loc x = k • t → V.loc x = C.A t) : C.Knows f g := by
  subst k
  obtain ⟨m,hm⟩ := V.unit_pair U C.pos hu hg
  intro v j
  obtain ⟨c,hc⟩ := U.Together V C.pos v (-j) j
  refine ⟨m • c,fun t => ?_⟩
  obtain ⟨x,hx⟩ := U.translates t
  obtain ⟨z,hz,hb⟩ := hc x
  have he := congrArg (ZMod.castHom hn F₂) (transport hm hb.flip)
  rw [map_intCast,map_mul,map_intCast,map_intCast,h _ _ hx,br_strip,hz,hx,smul_neg,sub_neg_eq_add,sub_neg_eq_add] at he
  rw [map_zsmul,smul_eq_mul,Int.cast_mul,mul_comm (m : F₂),← he]
  simp only [Int.cast_sub,bit]
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  rw [add_assoc (sign f (C.k • t+v) : F₂),← add_assoc (sign f (C.k • t+(v+C.k • j)) : F₂),CharTwo.add_self_eq_zero,zero_add]

lemma square (_hk : 0 < k) {A B : Plane →+ Plane}
    (h : ∀ t, ∀ x : W, U.loc x = k • t → V.loc x = A t)
    (l : ∀ t, ∀ x : W, V.loc x = k • t → U.loc x = B t)
    (t : Plane) : B (A t) = (k*k) • t := by
  obtain ⟨x,hx⟩ := U.translates t
  rw [← l (A t) (x^k) (by rw [V.pow,h _ _ hx]),U.pow,hx,mul_smul]

include U V in
theorem rigid_view (hk : 0 < k) (hn : 2 ∣ n) (hu : Rich u) (hf : Tail f u) (hg : Tail g u) :
    ∃ L : Plane ≃+ Plane, ∀ v, bit f v = bit g (L v) := by
  obtain ⟨A,hA⟩ := U.linear V hk
  obtain ⟨B,hB⟩ := V.linear U hk
  let C : Span := ⟨k,hk,A,B,V.square U hk hB hA,U.square V hk hA hB⟩
  exact Span.recover hu hf hg (U.knows V C rfl hn hu hg hA) (V.knows U C.flip rfl hn hu hf hB)

end View

end FiniteResidual.Shift
