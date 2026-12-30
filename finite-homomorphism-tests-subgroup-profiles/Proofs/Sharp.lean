module

public import Proofs.Minimal
public import Proofs.PencilDirect

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

def PlaneModel (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [Algebra (ZMod p) E]
    (a : E) (X : Type) [Group X] :=
  ∃ q : ((E × E) × D p) ≃ X,
    ∀ x y v w : E, ∀ d e : D p,
      q ((x,v),d) * q ((y,w),e) = q ((x+y,v+w+lin a d*y),d*e)

def SharpPair (n : ℕ) :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : Finite E) (a b : E)
    (X Y : Type) (_ : Group X) (_ : Group Y) (_ : Finite X) (_ : Finite Y),
    Module.finrank (ZMod 2) E = n ∧ (minpoly (ZMod 2) a).natDegree = n ∧
    (minpoly (ZMod 2) b).natDegree = n ∧ PlaneModel 2 a X ∧ PlaneModel 2 b Y ∧
    Nat.card X = 2^(2*n+2) ∧ Nat.card Y = 2^(2*n+2) ∧ IsEmpty (X ≃* Y) ∧
    Cut.Minimum hL X Y (2^(2*n-1)) ∧ Cut.Minimum hR X Y (2^(2*n+2))

namespace Cut
open Families

lemma plane_model (a : K) : PlaneModel 2 a (H 2 a) :=
  ⟨(H.coords 2 a).symm,fun _ _ _ _ _ _ => rfl⟩

theorem sharp (n : ℕ) (hn : 6 ≤ n) : SharpPair n := by
  let K := GaloisField 2 n
  let _ := Fintype.ofFinite K
  have h : finrank F K = n := GaloisField.finrank 2 (by omega)
  have hc : Nat.card K = 2^n := GaloisField.card _ _ (by omega)
  have hk : 16 < Nat.card K := by
    rw [hc]
    exact lt_of_lt_of_le (show 16 < 2^6 by decide) (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨y⟩ := has_degree h
  obtain ⟨x,hx⟩ := avoid hn h y.val
  obtain ⟨C⟩ := exists_cut (full_degree (by omega) x)
  have no (f : C.P →* H 2 y.val) : ¬Function.Injective f := by
    intro hi
    obtain ⟨d,e⟩ := obstruction (by omega) x.property C f hi hk
    exact hx d e
  have hniso : IsEmpty (H 2 x.val ≃* H 2 y.val) :=
    ⟨fun e => no (e.toMonoidHom.comp C.P.subtype) (e.injective.comp Subtype.val_injective)⟩
  refine ⟨K,inferInstance,inferInstance,inferInstance,x.val,y.val,H 2 x.val,H 2 y.val,
    inferInstance,inferInstance,inferInstance,inferInstance,h,x.property,y.property,
    plane_model _,plane_model _,H.card hc _,H.card hc _,hniso,?_,?_⟩
  · have hC := C.order hc (by omega)
    rw [← hC]
    apply left_min _ C.P.subtype Subtype.val_injective no
    intro T _ _ hT
    apply H.left (by omega) h x y
    rw [threshold,ite_eq_left rfl,← hC]
    exact fun hd => hT.not_ge (Nat.le_of_dvd Nat.card_pos hd)
  · rw [← H.card hc x.val]
    apply right_min _ ((H.card hc _).trans (H.card hc _).symm) hniso
    intro T _ _ hT
    apply Pencil.plane_right (by omega) h x y
    rw [← H.card hc x.val]
    exact fun hd => hT.not_ge (Nat.le_of_dvd Nat.card_pos hd)

end Cut
end TwoProfiles.Planes
