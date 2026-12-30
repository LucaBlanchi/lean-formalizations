module

public import Proofs.Factors

@[expose] public noncomputable section

namespace TwoProfiles.Tests

variable {m : ℕ} {Q T : Type} [Group Q] [Group T]

abbrev Ab (T : Type) [Group T] := {B : Subgroup T // IsMulCommutative B}

scoped instance (B : Ab T) : CommGroup B.val :=
  let _ := B.2
  comm B.val

namespace Act
open Finset SemidirectProduct
variable (A : Act Q) (r : Q →* T) (B : Ab T)

def intertwine : Subgroup (A →* B.val) where
  carrier := {u | ∀ q x, (u (A.ρ q x)).val = MulAut.conj (r q) (u x).val}
  one_mem' := by
    intro q x
    exact (map_one (MulAut.conj (r q))).symm
  mul_mem' {u v} hu hv := by
    intro q x
    change (u (A.ρ q x)).val * (v (A.ρ q x)).val =
      MulAut.conj (r q) ((u x).val * (v x).val)
    rw [hu q x,hv q x,map_mul]
  inv_mem' {u} hu := by
    intro q x
    change (u (A.ρ q x)).val⁻¹ = MulAut.conj (r q) (u x).val⁻¹
    rw [hu q x,map_inv]

def right := Nat.card (A.intertwine r B)

theorem right_smooth [Finite T] (h : A.Killed m) : Smooth m (A.right r B) := by
  apply smooth_of_killed (G := A.intertwine r B)
  intro x
  apply Subtype.ext
  apply MonoidHom.ext
  intro a
  change (x.val ^ m) a = 1
  rw [MonoidHom.pow_apply,← map_pow,h a,map_one]

def image (f : A.Split →* T) : Ab T :=
  ⟨(f.comp inl).range,IsMulCommutative.of_comm (by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    apply Subtype.ext
    change (f.comp inl) x * (f.comp inl) y = (f.comp inl) y * (f.comp inl) x
    rw [← map_mul,mul_comm, map_mul])⟩

abbrev Restricted := {f : A.Split →* T // A.image f ≤ B}

def base (f : A.Restricted B) : Q →* T := f.val.comp inr

def from_split (f : {f : A.Restricted B // A.base B f = r}) : A.intertwine r B :=
  ⟨(f.val.val.comp inl).codRestrict B.val (fun x => f.val.property (show
    (f.val.val.comp inl) x ∈ (f.val.val.comp inl).range from ⟨_,rfl⟩)),by
    intro q x
    change f.val.val (inl (A.ρ q x)) = MulAut.conj (r q) (f.val.val (inl x))
    rw [inl_aut,map_mul,map_mul,← DFunLike.congr_fun f.2 q]
    change f.val.val (inr q) * _ * f.val.val (inr q⁻¹) = _ * _ * (f.val.val (inr q))⁻¹
    rw [map_inv,map_inv]; rfl⟩

def to_split (u : A.intertwine r B) : {f : A.Restricted B // A.base B f = r} := by
  have hc : ∀ q, (B.val.subtype.comp u.val).comp (A.ρ q).toMonoidHom =
      (MulAut.conj (r q)).toMonoidHom.comp (B.val.subtype.comp u.val) :=
    fun q => MonoidHom.ext fun x => u.2 q x
  let f : A.Split →* T := lift (B.val.subtype.comp u.val) r hc
  refine ⟨⟨f,?_⟩,lift_comp_inr _ _ hc⟩
  change (f.comp inl).range ≤ B.val
  unfold f
  rw [lift_comp_inl]
  rintro _ ⟨x,rfl⟩
  exact (u.val x).property

lemma to_split_inl (u : A.intertwine r B) :
    (A.to_split r B u).val.val.comp inl = B.val.subtype.comp u.val :=
  lift_comp_inl _ _ (fun q => MonoidHom.ext fun x => u.2 q x)

theorem right_equiv :
    Nat.card {f : A.Restricted B // A.base B f = r} = A.right r B := by
  apply Nat.card_congr
  exact {
    toFun := A.from_split r B
    invFun := A.to_split r B
    left_inv x := Subtype.ext (Subtype.ext (hom_ext (A.to_split_inl r B _)
      ((A.to_split r B (A.from_split r B x)).2.trans x.2.symm)))
    right_inv x := by
      apply Subtype.ext
      apply MonoidHom.ext
      intro a
      apply Subtype.ext
      exact DFunLike.congr_fun (A.to_split_inl r B x) a }

theorem right_count [Finite T] [Finite Q] [Fintype (Q →* T)] :
    Nat.card (A.Restricted B) = ∑ r : Q →* T, A.right r B := by
  rw [card_sum (A.base B)]
  exact sum_congr rfl fun r _ => A.right_equiv r B

variable {ι : Type} [Fintype ι] (U : ι → Act Q)

def pull {A C : Act Q} (f : A →* C) (hf : A.Respects C f)
    (u : C.intertwine r B) : A.intertwine r B :=
  ⟨u.val.comp f,fun q x => by
    simp only [MonoidHom.comp_apply,hf q]
    exact u.2 q (f x)⟩

lemma right_iso {C : Act Q} (e : A ≃* C) (he : A.Respects C e) :
    A.right r B = C.right r B := by
  apply Nat.card_congr
  exact {
    toFun := pull r B e.symm.toMonoidHom he.symm
    invFun := pull r B e.toMonoidHom he
    left_inv _ := Subtype.ext (MonoidHom.ext fun _ => congrArg _ (e.symm_apply_apply _))
    right_inv _ := Subtype.ext (MonoidHom.ext fun _ => congrArg _ (e.apply_symm_apply _)) }

theorem right_pi : (pi U).right r B = ∏ i, (U i).right r B := by
  classical
  unfold right
  rw [← Nat.card_pi]
  apply Nat.card_congr
  refine {
    toFun := fun u i => pull r B (incl U i) (incl_resp U i) u
    invFun := fun v => ∏ i, pull r B (proj U i) (proj_resp U i) (v i)
    left_inv := ?_
    right_inv := ?_ }
  · intro u
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    rw [SubmonoidClass.coe_finsetProd,MonoidHom.finsetProd_apply]
    change ∏ i, u.val (incl U i (proj U i x)) = u.val x
    rw [← map_prod,incl_proj]
  · intro v
    funext i
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change (↑(∏ j, pull r B (proj U j) (proj_resp U j) (v j)) :
      pi U →* B.val) (incl U i x) = (v i).val x
    rw [SubmonoidClass.coe_finsetProd,MonoidHom.finsetProd_apply]
    change ∏ j, (v j).val (proj U j (incl U i x)) = (v i).val x
    rw [prod_eq_single i]
    · exact congrArg (v i).val (Pi.mulSingle_eq_same (M := fun j => (U j).M) i x)
    · intro j _ hj
      rw [show proj U j (incl U i x) = 1 from Pi.mulSingle_eq_of_ne
        (M := fun j => (U j).M) hj x,map_one]
    · simp

end Act
end TwoProfiles.Tests
