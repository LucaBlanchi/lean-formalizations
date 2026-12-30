module

public import Proofs.CoBasis

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

namespace Orbit
variable (P : Subgroup Q) (A : Act P) (r : Q →* T) (B : Ab T)

def core : Subgroup T where
  carrier := {x | ∀ q, MulAut.conj (r q) x ∈ B.val}
  one_mem' q := by rw [map_one]; exact B.val.one_mem
  mul_mem' {x y} hx hy q := by rw [map_mul]; exact B.val.mul_mem (hx q) (hy q)
  inv_mem' {x} hx q := by rw [map_inv]; exact B.val.inv_mem (hx q)

lemma core_le : core r B ≤ B.val := fun x hx => by simpa using hx 1

def stable : Ab T :=
  ⟨core r B,IsMulCommutative.of_comm fun x y => by
    let j := Subgroup.inclusion (core_le r B)
    exact Subtype.ext (congrArg (fun w : B.val => w.val) (mul_comm (j x) (j y)))⟩

abbrev maps := A.intertwine (r.comp P.subtype) (stable r B)

def conj_map (u : maps P A r B) (q : Q) : A →* B.val :=
  ((MulAut.conj (r q⁻¹)).toMonoidHom.comp ((stable r B).val.subtype.comp u.val)).codRestrict B.val
    (fun x => (u.val x).property q⁻¹)

lemma comp_conj (x : T) (q g : Q) :
    MulAut.conj (r q) (MulAut.conj (r g) x) = MulAut.conj (r (q*g)) x := by
  rw [map_mul,map_mul]; rfl

lemma compatible (u : maps P A r B) (q : Q) (p : P) (x : A) :
    conj_map P A r B u (p.val*q) x = conj_map P A r B u q (A.ρ p⁻¹ x) := by
  apply Subtype.ext
  change MulAut.conj (r (p.val*q)⁻¹) (u.val x).val =
    MulAut.conj (r q⁻¹) (u.val (A.ρ p⁻¹ x)).val
  rw [u.2,mul_inv_rev,MonoidHom.comp_apply,Subgroup.subtype_apply,Subgroup.coe_inv,comp_conj]

variable [Finite Q]

def drop (v : (coinduce P A).intertwine r B) : maps P A r B :=
  ⟨(B.val.subtype.comp (v.val.comp (insert P A))).codRestrict (core r B) (by
    intro x q
    change MulAut.conj (r q) (v.val (insert P A x)).val ∈ B.val
    rw [← v.2]
    exact Subtype.property _),fun p x => by
    change (v.val (insert P A (A.ρ p x))).val = _
    rw [insert_resp]
    exact v.2 p.val _⟩

lemma drop_inj : Function.Injective (drop P A r B) := by
  intro u v e
  apply Subtype.ext
  apply ext_atom P A
  intro q x
  have he : (u.val (insert P A x)).val = (v.val (insert P A x)).val :=
    congrArg (fun w : maps P A r B => (w.val x).val) e
  apply Subtype.ext
  rw [atom,u.2,v.2,he]

lemma drop_surj : Function.Surjective (drop P A r B) := by
  intro u
  let _ := Fintype.ofFinite (Q ⧸ P)
  let v := integrate P A (conj_map P A r B u)
  have he (q : Q) (x : A) : (v (atom P A q x)).val =
      MulAut.conj (r q⁻¹) (u.val x).val := congrArg Subtype.val
    (integrate_atom P A _ (compatible P A r B u) q x)
  have hv : v ∈ (coinduce P A).intertwine r B := by
    intro g x
    let f := B.val.subtype.comp (v.comp ((coinduce P A).ρ g).toMonoidHom)
    let w := (MulAut.conj (r g)).toMonoidHom.comp (B.val.subtype.comp v)
    have h : f = w := by
      apply ext_atom P A
      intro q y
      change (v ((coinduce P A).ρ g (atom P A q y))).val =
        MulAut.conj (r g) (v (atom P A q y)).val
      rw [atom_mul,he,he,comp_conj,mul_inv_rev,inv_inv]
    exact DFunLike.congr_fun h x
  refine ⟨⟨v,hv⟩,Subtype.ext (MonoidHom.ext fun x => Subtype.ext ?_)⟩
  change (v (insert P A x)).val = (u.val x).val
  have h := he 1 x
  rw [atom,inv_one,one_apply,map_one,map_one] at h
  exact h

theorem co_right : (coinduce P A).right r B = A.right (r.comp P.subtype) (stable r B) :=
  Nat.card_congr (Equiv.ofBijective _ ⟨drop_inj P A r B,drop_surj P A r B⟩)

end Orbit

end TwoProfiles.Tests.Act
