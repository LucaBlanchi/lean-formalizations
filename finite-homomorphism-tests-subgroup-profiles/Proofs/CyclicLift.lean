module

public import Proofs.PencilDirect

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

open Multiplicative
variable {C : Frame p K}

def cy_split (C : Frame p K) (a : K) :
    ((cyclic C).action a).Split ≃* G C a where
  toFun x := ⟨x.left.toAdd,x.right.toAdd⟩
  invFun x := ⟨ofAdd x.v,ofAdd x.t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply G.ext
    · let u : C.V := x.left.toAdd
      let v : C.V := y.left.toAdd
      change u + (v+C.soc ((x.right.toAdd • a)*C.top v)) =
        u+v+C.soc (x.right.toAdd • (a*C.top v))
      rw [smul_mul_assoc,add_assoc]
    · rfl

lemma iso_t (R : Arrangement C a b) (H : ProperSub (G C a)) :
    ∃ e : H.val ≃* (R.act H).val, ∀ x, (e x).val.t = x.val.t := by
  change ∃ e : H.val ≃* R.push H, ∀ x, (e x).val.t = x.val.t
  by_cases hn : G.horizontal H.val ≠ ⊤
  · let i : Proper (ZMod p) K := ⟨_,hn⟩
    rw [R.push_eq H i rfl]
    exact ⟨(R.d i).iso H.val rfl,fun x => (R.d i).send_t _⟩
  have he : R.push H = G.V C b := by rw [Arrangement.push,dite_eq_right hn]
  rw [he,G.proper_full H.2 (not_ne_iff.mp hn)]
  exact ⟨(G.v_equiv C a).symm.trans (G.v_equiv C b),fun x => (G.memV.mp x.2).symm⟩

abbrev CyLift (C : Frame p K) (a : K) (q : T →* Multiplicative (ZMod p)) :=
  {f : T →* G C a // ∀ t, (f t).t = (q t).toAdd}

lemma cy_le [Finite T] (R : Arrangement C a b)
    (ht : ¬Nat.card (G C a) ∣ Nat.card T) (q : T →* Multiplicative (ZMod p)) :
    Nat.card (CyLift C a q) ≤ Nat.card (CyLift C b q) := by
  choose e he using iso_t R
  let I (f : CyLift C a q) := imageOf ht f.val
  let g (f : CyLift C a q) : CyLift C b q :=
    ⟨(R.act (I f)).val.subtype.comp ((e (I f)).toMonoidHom.comp f.val.rangeRestrict),
      fun x => (he (I f) (f.val.rangeRestrict x)).trans (f.property x)⟩
  have hg (f : CyLift C a q) : (g f).val.range = (R.act (I f)).val := by
    ext x
    refine ⟨by rintro ⟨t,rfl⟩; exact (e (I f) (f.val.rangeRestrict t)).property,fun hx => ?_⟩
    obtain ⟨y,hy⟩ := (e (I f)).surjective ⟨x,hx⟩
    obtain ⟨t,ht⟩ := f.val.rangeRestrict_surjective y
    exact ⟨t,congrArg Subtype.val ((congrArg (e (I f)) ht).trans hy)⟩
  apply Nat.card_le_card_of_injective g
  intro f f' hh
  have eq : I f = I f' := R.perm.injective (Subtype.ext
    ((hg f).symm.trans ((congrArg (fun w => w.val.range) hh).trans (hg f'))))
  let back (i : ProperSub (G C a)) (x : G C b) :=
    if h : x ∈ (R.act i).val then ((e i).symm ⟨x,h⟩).val else 1
  have inv (f : CyLift C a q) (t : T) : back (I f) ((g f).val t) = f.val t := by
    change back _ (e (I f) (f.val.rangeRestrict t)).val = _
    unfold back
    rw [dite_eq_left (Subtype.property _)]
    exact congrArg Subtype.val ((e (I f)).symm_apply_apply (f.val.rangeRestrict t))
  exact Subtype.ext (MonoidHom.ext fun t => by rw [← inv f,hh,eq,inv])

lemma cy_left [Finite T] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (x y : Degree p n K) (C : Frame p K) (ht : ¬Nat.card C.V * p ∣ Nat.card T)
    (q : T →* Multiplicative (ZMod p)) :
    ((cyclic C).action x.val).left q = ((cyclic C).action y.val).left q := by
  have eq (a : K) : ((cyclic C).action a).left q = Nat.card (CyLift C a q) := by
    let M := (cyclic C).action a
    refine (Nat.card_congr (M.left_equiv q).symm).trans (Nat.card_congr
      (Equiv.subtypeEquiv (hom_congr (MulEquiv.refl T) (cy_split C a)) ?_))
    intro f
    exact ⟨fun h t => congrArg toAdd (DFunLike.congr_fun h t),fun h => MonoidHom.ext
      fun t => toAdd.injective (h t)⟩
  have h' : n-1+1 = finrank (ZMod p) K := by omega
  have hx : n-1 < (minpoly (ZMod p) x.val).natDegree := by rw [x.property]; omega
  have hy : n-1 < (minpoly (ZMod p) y.val).natDegree := by rw [y.property]; omega
  obtain ⟨e,he⟩ := matching h' _ _ hx hy
  let R : Arrangement C x.val y.val :=
    ⟨e,fun i => (transport C (full_degree hn x) (full_degree hn y) (he i)).some⟩
  rw [eq,eq]
  exact le_antisymm (cy_le R (by rwa [G.card]) q) (cy_le R.symm (by rwa [G.card]) q)

end Pencil
end TwoProfiles.Families
