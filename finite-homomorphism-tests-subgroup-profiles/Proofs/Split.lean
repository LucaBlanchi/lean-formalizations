module

public import Proofs.Extension

@[expose] public noncomputable section

namespace TwoProfiles.Tests

variable {Q G : Type} [Group Q] [Group G] {m b : ℕ}

namespace Ext

variable {A : Act Q} (f : G →* Q) (α : G → A)
    (h : ∀ x y, α (x*y) = α x * A.ρ (f x) (α y))

include h in
lemma crossed_one : α 1 = 1 := by
  have e := h 1 1
  rw [map_one,A.one_apply,one_mul] at e
  exact mul_left_cancel (show α 1 * α 1 = α 1 * 1 by rw [← e,mul_one])

def complement (h : ∀ x y, α (x*y) = α x * A.ρ (f x) (α y)) : Subgroup G where
  carrier := {x | α x = 1}
  one_mem' := crossed_one f α h
  mul_mem' {x y} hx hy := by
    change α x = 1 at hx
    change α y = 1 at hy
    change α (x*y) = 1
    rw [h,hx,hy,map_one,one_mul]
  inv_mem' {x} hx := by
    change α x = 1 at hx
    have e := h x⁻¹ x
    rw [inv_mul_cancel,crossed_one f α h,hx,map_one,mul_one] at e
    exact e.symm

lemma split (h : ∀ x y, α (x*y) = α x * A.ρ (f x) (α y))
    (j : A →* G) (hj : ∀ x, α (j x) = x)
    (hc : ∀ g x, j (A.ρ (f g) x) = g * j x * g⁻¹) :
    Nonempty ((A.restrict (f.comp (complement f α h).subtype)).Split ≃* G) := by
  let D := complement f α h
  let B := A.restrict (f.comp D.subtype)
  let t : B.Split →* G := SemidirectProduct.lift j D.subtype
    (fun g => MonoidHom.ext fun x => hc g x)
  have ht (x : B.Split) : α (t x) = x.left := by
    change α (j x.left * x.right.val) = x.left
    erw [h,hj,show α x.right.val = 1 from x.right.2,map_one,mul_one]
  refine ⟨MulEquiv.ofBijective t ⟨?_,?_⟩⟩
  · intro x y he
    have hl := (ht x).symm.trans ((congrArg α he).trans (ht y))
    apply SemidirectProduct.ext hl
    apply Subtype.ext
    change j x.left * x.right.val = j y.left * y.right.val at he
    rw [hl] at he
    exact mul_left_cancel he
  intro g
  have hx : (j (α g))⁻¹ * g ∈ D := by
    change α ((j (α g))⁻¹ * g) = 1
    have e := h (j (α g)) ((j (α g))⁻¹ * g)
    rw [mul_inv_cancel_left,hj] at e
    apply (A.ρ (f (j (α g)))).injective
    rw [map_one]
    exact mul_left_cancel (show α g * _ = α g * 1 by rw [← e,mul_one])
  exact ⟨⟨α g,⟨_,hx⟩⟩,mul_inv_cancel_left _ _⟩

end Ext

structure Shape (G : Type) [Group G] (m b r : ℕ) where
  D : FG
  size : Nat.card D ≤ r
  ι : Type
  [idx : Fintype ι]
  U : ι → Act D
  killed : ∀ i, (U i).Killed m
  small : ∀ i, Nat.card (U i) ≤ b
  e : (Act.pi U).Split ≃* G
attribute [instance] Shape.idx

open Ext
variable [Finite G] [Finite Q]

theorem reduce_extension (h : Extension Q m G)
    (hb : ∀ U : Act Q, U.Killed m → U.Indec → Nat.card U ≤ b) :
    Nonempty (Shape G m b (Nat.card Q * Act.limit Q b)) := by
  obtain ⟨f,hf,hc,hk⟩ := h
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp hf
  let A := kernel f s hs
  obtain ⟨t⟩ := Act.trim A (m := m) hk (cocycle f s hs) hb
  let B := Act.pi t.U
  let α (x : G) : B := t.d (coord f s hs x)
  have ha (x y) : α (x*y) = α x * B.ρ (f x) (α y) := by
    unfold α
    rw [coord_mul,map_mul,t.kill,mul_one,map_mul,t.dr]
  let j : B →* G := f.ker.subtype.comp t.j
  have hj (x) : α (j x) = x := by
    change t.d (coord f s hs (t.j x).val) = x
    rw [coord_ker,map_mul,t.dj,show t.d (coord f s hs 1) = 1 from crossed_one f α ha,mul_one]
  have hconj (g x) : j (B.ρ (f g) x) = g * j x * g⁻¹ := by
    change (t.j ((Act.pi t.U).ρ (f g) x)).val = _
    rw [t.jr]
    exact congrArg Subtype.val (conj_eq f _ g (hs (f g)) (t.j x))
  obtain ⟨e⟩ := split f α ha j hj hconj
  let D := complement f α ha
  let w (x : D) : Q × t.d.ker := (f x,⟨coord f s hs x,x.2⟩)
  have hw : Function.Injective w := by
    intro x y hxy
    have h1 : f x = f y := congrArg Prod.fst hxy
    have h2 : coord f s hs x = coord f s hs y := congrArg (fun z => z.2.val) hxy
    have h3 : x.val * (s (f x))⁻¹ = y.val * (s (f y))⁻¹ := congrArg Subtype.val h2
    rw [h1] at h3
    exact Subtype.ext (mul_right_cancel h3)
  have hd := Nat.card_le_card_of_injective w hw
  rw [Nat.card_prod] at hd
  let V (i) := (t.U i).restrict (f.comp D.subtype)
  let r : (Act.pi V).Split ≃* (B.restrict (f.comp D.subtype)).Split :=
    SemidirectProduct.congr (MulEquiv.refl B.M) (MulEquiv.refl ↥D)
      (fun _ => MulEquiv.ext fun _ => rfl)
  exact ⟨⟨⟨D⟩,hd.trans (Nat.mul_le_mul_left _ t.bound),t.ι,
    V,t.killed,t.size,r.trans e⟩⟩

end TwoProfiles.Tests
