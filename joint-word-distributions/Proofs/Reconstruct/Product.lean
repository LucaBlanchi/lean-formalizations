module
public import Proofs.Reconstruct.Transfer
public import Proofs.Reconstruct.Supplement
@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H L : Type} [Group G] [Group H] [Group L] {p : ℕ} [Fact p.Prime] [Finite G] [Finite H]

theorem factor (exp : ∀ a : G, a ^ p = 1) (f : L →* G)
    (inj : Injective f) (onto : Surjective ((coset G).comp f)) :
    ∃ (C : Type) (_ : CommGroup C) (_ : Finite C),
      (∀ a : C, a ^ p = 1) ∧ Nonempty (L × C ≃* G) := by
  obtain ⟨C,hC,eC⟩ := central_supplement exp f.range
  let _ : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun a b => Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp b.val.2 a.val.val)) }
  let m : L × C →* G :=
    { toFun := fun x => f x.1 * x.2.val.val
      map_one' := by simp
      map_mul' := by
        rintro ⟨a,b⟩ ⟨u,v⟩
        simp only [Prod.mk_mul_mk, map_mul,Subgroup.coe_mul,mul_assoc]
        rw [← mul_assoc (f u),Subgroup.mem_center_iff.mp b.val.2,mul_assoc] }
  have injm : Injective m := by
    apply (injective_iff_map_eq_one m).mpr
    rintro ⟨a,b⟩ hb
    change f a * b.val.val = 1 at hb
    have e : b = 1 := eC b ⟨a⁻¹,by rw [map_inv]; exact (inv_eq_of_mul_eq_one_right hb)⟩
    subst b
    simp at hb
    exact Prod.ext (inj (hb.trans (map_one f).symm)) rfl
  have sur : Surjective m := by
    intro x
    obtain ⟨l,z,rfl⟩ := decompose f onto x
    obtain ⟨c,⟨d,a,rfl⟩,he⟩ := hC z
    refine ⟨(l*a,c),?_⟩
    change f (l*a) * c.val.val = _
    rw [map_mul,mul_assoc,he]
  refine ⟨C,inferInstance,inferInstance,fun c => ?_,⟨MulEquiv.ofBijective m ⟨injm,sur⟩⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  simp [exp]

theorem product_iso [Finite L] (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (same : Nat.card G = Nat.card H) (f : L →* G) (g : L →* H) (fi : Injective f)
    (gi : Injective g) (fs : Surjective ((coset G).comp f))
    (gs : Surjective ((coset H).comp g)) : Nonempty (G ≃* H) := by
  obtain ⟨C,_,_,ec,⟨u⟩⟩ := factor expG f fi fs
  obtain ⟨D,_,_,ed,⟨v⟩⟩ := factor expH g gi gs
  have e := (Nat.card_congr u.toEquiv).trans (same.trans (Nat.card_congr v.toEquiv).symm)
  rw [Nat.card_prod,Nat.card_prod] at e
  obtain ⟨t⟩ := elementary_iso ec ed (Nat.eq_of_mul_eq_mul_left Nat.card_pos e)
  exact ⟨u.symm.trans (((MulEquiv.refl L).prodCongr t).trans v)⟩

end WordTests.Reconstruct
