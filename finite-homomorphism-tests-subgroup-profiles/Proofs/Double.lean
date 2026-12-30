module

public import Proofs.OrbitSection
public import Mathlib.GroupTheory.DoubleCoset

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]
namespace Orbit
variable (P : Subgroup Q) (A : Act P) (r : T →* Q)

abbrev I := Quotient (DoubleCoset.setoid (P : Set Q) (r.range : Set Q))

def U (i : I P r) := P.comap ((MulAut.conj i.out).toMonoidHom.comp r)

def k (i : I P r) : U P r i →* P :=
  (((MulAut.conj i.out).toMonoidHom.comp r).comp (U P r i).subtype).codRestrict P
    (fun x => x.property)

lemma move (i : I P r) (u : U P r i) : i.out * r u.val = (k P r i u).val * i.out := by
  change _ = i.out * r u.val * i.out⁻¹ * i.out
  rw [inv_mul_cancel_right]

lemma exists_decomp (q : Q) : ∃ (i : I P r) (p : P) (t : T), q = p.val * i.out * r t := by
  let i := DoubleCoset.mk P r.range q
  obtain ⟨p,hp,_,⟨t,rfl⟩,h⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' i)
  exact ⟨i,⟨p,hp⟩,t,h⟩

abbrev Bundle := ∀ i : I P r, Section (U P r i) A (k P r i)

def wire (w : Bundle P A r) (i : I P r) (p : P) (t s : T) : A :=
  A.ρ p (((w i).val t)⁻¹ * (w i).val (t*s))

lemma wire_eq (w : Bundle P A r) (i j : I P r) (p p' : P) (t t' : T)
    (e : p.val * i.out * r t = p'.val * j.out * r t') (s : T) :
    wire P A r w i p t s = wire P A r w j p' t' s := by
  have he (i : I P r) (p : P) (t : T) :
      DoubleCoset.mk P r.range (p.val*i.out*r t) = i :=
    ((DoubleCoset.eq (H := P) (K := r.range) (a := i.out) (b := p.val*i.out*r t)).mpr ⟨_,p.2,_,⟨t,rfl⟩,rfl⟩).symm.trans (DoubleCoset.out_eq' i)
  have heq : i = j := by rw [← he i p t,e,he]
  subst j
  have hy : i.out * r (t'*t⁻¹) * i.out⁻¹ = (p'⁻¹*p : P).val := by
    rw [map_mul,map_inv,← mul_assoc,Subgroup.coe_mul,Subgroup.coe_inv]
    apply mul_right_cancel (b := i.out)
    rw [inv_mul_cancel_right,mul_assoc p'.val⁻¹]
    apply mul_right_cancel (b := r t)
    rw [inv_mul_cancel_right,mul_assoc p'.val⁻¹,e,← mul_assoc p'.val⁻¹,inv_mul_cancel_left]
  let u : U P r i := ⟨t'*t⁻¹,show i.out * r (t'*t⁻¹) * i.out⁻¹ ∈ P by
    rw [hy]; exact Subtype.property _⟩
  have hu : k P r i u = p'⁻¹*p := Subtype.ext hy
  have ht : t' = u.val * t := (inv_mul_cancel_right _ _).symm
  unfold wire
  rw [ht,mul_assoc u.val,(w i).2 u,(w i).2 u,mul_inv_rev,mul_assoc,inv_mul_cancel_left,
    ← map_inv,← map_mul,← A.mul_apply,hu,mul_inv_cancel_left]

lemma has_wire (w : Bundle P A r) (q : Q) (s : T) :
    ∃ z : A, ∀ (i : I P r) (p : P) (t : T), q = p.val * i.out * r t →
      z = wire P A r w i p t s := by
  obtain ⟨i,p,t,rfl⟩ := exists_decomp P r q
  exact ⟨_,fun j p' t' h => wire_eq P A r w i j p p' t t' h s⟩

end Orbit

end TwoProfiles.Tests.Act
