module

public import Proofs.PencilKer

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

open Multiplicative
variable {B : Ab T} {r : P →* T} {t : P →* D}
  (d : DualMatch (ZMod p) a b)

def liftAt (W : Submodule (ZMod p) K) := (A.lift (d.S W)).choose

lemma lift_top (W : Submodule (ZMod p) K) (x : A.V) :
    A.top (A.liftAt d W x) = d.S W (A.top x) := (A.lift (d.S W)).choose_spec.1 x

lemma lift_soc (W : Submodule (ZMod p) K) (x : K) :
    A.liftAt d W (A.soc x) = A.soc (d.S W x) := (A.lift (d.S W)).choose_spec.2 x

lemma low_transfer (f : Multiplicative A.V →* B.val) {W : Submodule (ZMod p) K}
    (hw : A.low (B := B) f = W) (hne : W ≠ ⊥) (q : D) (x : A.V) :
    f (ofAdd ((A.liftAt d W).symm (A.shear b q x))) =
      f (ofAdd (A.shear a q ((A.liftAt d W).symm x))) := by
  let e := A.liftAt d W
  let y := e.symm x
  have ht : A.top x = d.S W (A.top y) := by
    rw [← A.lift_top]; exact congrArg A.top (e.apply_symm_apply x).symm
  let u := A.lin a q * A.top y
  let v := (d.S W).symm (A.lin b q * A.top x)
  have he : u-v ∈ W := by
    rw [d.mem,map_sub,show d.S W v = _ from (d.S W).apply_symm_apply _,ht]
    exact A.defect d hne q (A.top y)
  rw [← hw] at he
  have hz : f (ofAdd (A.soc (u-v))) = 1 := he
  rw [map_sub] at hz
  change f (ofAdd (A.soc u) / ofAdd (A.soc v)) = 1 at hz
  rw [map_div,div_eq_one] at hz
  have hv : e.symm (A.soc (A.lin b q * A.top x)) = A.soc v := by
    apply e.injective
    rw [e.apply_symm_apply,A.lift_soc,show d.S W v = _ from (d.S W).apply_symm_apply _]
  rw [shear,shear,map_add,hv]
  change f (ofAdd y * ofAdd (A.soc v)) = f (ofAdd y * ofAdd (A.soc u))
  rw [map_mul,map_mul,hz]

def push (f : ((A.action a).restrict t).intertwine r B) {W : Submodule (ZMod p) K}
    (hw : A.low (B := B) f.val = W) (hne : W ≠ ⊥) :
    ((A.action b).restrict t).intertwine r B := by
  let e := A.liftAt d W
  let g : Multiplicative A.V →* B.val := {
    toFun x := f.val (ofAdd (e.symm x.toAdd))
    map_one' := by change f.val (ofAdd (e.symm 0)) = _; rw [map_zero]; exact map_one _
    map_mul' x y := by
      change f.val (ofAdd (e.symm (x.toAdd+y.toAdd))) = _
      rw [map_add]
      exact map_mul _ _ _ }
  refine ⟨g,fun q x => ?_⟩
  let y : A.V := (show Multiplicative A.V from x).toAdd
  exact (congrArg Subtype.val (A.low_transfer d f.val hw hne (t q) y)).trans
    (f.property q (ofAdd (e.symm y)))

lemma push_low (f : ((A.action a).restrict t).intertwine r B) {W : Submodule (ZMod p) K}
    (hw : A.low (B := B) f.val = W) (hne : W ≠ ⊥) :
    A.low (B := B) (A.push d f hw hne).val = d.mate W := by
  ext x
  obtain ⟨y,rfl⟩ := (d.S W).surjective x
  rw [← d.mem]
  change f.val (ofAdd ((A.liftAt d W).symm (A.soc (d.S W y)))) = 1 ↔ _
  rw [← A.lift_soc,AddEquiv.symm_apply_apply]
  exact (show y ∈ A.low (B := B) f.val ↔ y ∈ W by rw [hw])

lemma right_le [Finite P] [Finite T] (ha : Full p a)
    (t : P →* D) (ht : Function.Surjective t) (r : P →* T) (B : Ab T)
    (h : ¬Nat.card A.V * Nat.card D ∣ Nat.card T) (d : DualMatch (ZMod p) a b) :
    ((A.action a).restrict t).right r B ≤ ((A.action b).restrict t).right r B := by
  let W (f : ((A.action a).restrict t).intertwine r B) := A.low (B := B) f.val
  have hn (f) : W f ≠ ⊥ := A.low_ne ha ht f (A.no_injection ha t ht r B h f)
  apply Nat.card_le_card_of_injective (fun f => A.push d f rfl (hn f))
  intro f g he
  have hh : W f = W g := d.inj ((A.push_low d f rfl (hn f)).symm.trans
    ((congrArg (fun u => A.low (B := B) u.val) he).trans (A.push_low d g rfl (hn g))))
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  let y : A.V := (show Multiplicative A.V from x).toAdd
  obtain ⟨v,hv⟩ := (A.liftAt d (W f)).symm.surjective y
  have e := congrArg (fun u : ((A.action b).restrict t).intertwine r B => u.val (ofAdd v)) he
  change f.val (ofAdd ((A.liftAt d (W f)).symm v)) =
    g.val (ofAdd ((A.liftAt d (W g)).symm v)) at e
  rw [← hh,hv] at e
  exact e

end Pencil
end TwoProfiles.Families
