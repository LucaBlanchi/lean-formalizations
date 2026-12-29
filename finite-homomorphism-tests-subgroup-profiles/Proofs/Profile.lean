module
public import Proofs.Distinct
public import Mathlib.GroupTheory.QuotientGroup.Basic
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {I G H T E : Type} [Group G] [Group H] [Group T] [Group E]

theorem comp_lift (x : I → G) (f : G →* H) :
    FreeGroup.lift (fun i => f (x i)) = f.comp (FreeGroup.lift x) :=
  FreeGroup.ext_hom _ _ (by simp)

theorem product_lift (x : I → G) (y : I → E) (w : FreeGroup I) :
    FreeGroup.lift (fun i => (x i,y i)) w = (FreeGroup.lift x w,FreeGroup.lift y w) := by
  apply Prod.ext
  · exact DFunLike.congr_fun (comp_lift (fun i => (x i,y i)) (MonoidHom.fst _ _)).symm w
  exact DFunLike.congr_fun (comp_lift (fun i => (x i,y i)) (MonoidHom.snd _ _)).symm w

theorem times (E : Type) [Group E] (e : (I → G) ≃ (I → H)) (h : ∀ x, Same x (e x)) :
    ∃ r : (I → G × E) ≃ (I → H × E), ∀ x, Same x (r x) := by
  let d (A : Type) := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => E)
  refine ⟨((d G).trans (Equiv.prodCongr e (Equiv.refl _))).trans (d H).symm,fun x w => ?_⟩
  let y (i : I) := (x i).1
  let z (i : I) := (x i).2
  change FreeGroup.lift (fun i => (y i,z i)) w = 1 ↔ FreeGroup.lift (fun i => (e y i,z i)) w = 1
  rw [product_lift,product_lift,Prod.ext_iff,Prod.ext_iff]
  exact and_congr (h y w) Iff.rfl

abbrev Gen (I T : Type) [Group T] := {x : I → T // Function.Surjective (FreeGroup.lift x)}
abbrev Copies (T G : Type) [Group T] [Group G] := {P : Subgroup G // Nonempty (T ≃* P)}
abbrev Marked (I T G : Type) [Group T] [Group G] :=
  {x : I → G // Nonempty (T ≃* (FreeGroup.lift x).range)}

theorem same_range (x : I → G) (y : I → H) (h : Same x y) :
    Nonempty ((FreeGroup.lift x).range ≃* (FreeGroup.lift y).range) := by
  have he : (FreeGroup.lift x).ker = (FreeGroup.lift y).ker := SetLike.ext fun w => h w
  exact ⟨(QuotientGroup.quotientKerEquivRange _).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq he).trans (QuotientGroup.quotientKerEquivRange _))⟩

def embed (P : Copies T G) : T →* G := P.val.subtype.comp P.property.some.toMonoidHom

theorem embed_inj (P : Copies T G) : Function.Injective (embed P) :=
  Subtype.val_injective.comp P.property.some.injective

theorem image_eq (P : Copies T G) (x : Gen I T) :
    (FreeGroup.lift (fun i => embed P (x.val i))).range = P.val := by
  rw [comp_lift]
  ext g
  constructor
  · rintro ⟨w,rfl⟩
    exact (P.property.some (FreeGroup.lift x.val w)).property
  intro hg
  obtain ⟨t,ht⟩ := P.property.some.surjective ⟨g,hg⟩
  obtain ⟨w,rfl⟩ := x.property t
  exact ⟨w,congrArg Subtype.val ht⟩

def put (P : Copies T G) (x : Gen I T) : Marked I T G :=
  ⟨fun i => embed P (x.val i), by rw [image_eq P x]; exact P.property⟩

theorem put_bij : Function.Bijective (fun p : Copies T G × Gen I T => put p.1 p.2) := by
  constructor
  · rintro ⟨P,x⟩ ⟨Q,y⟩ e
    have eq : P = Q := Subtype.ext ((image_eq P x).symm.trans
      ((congrArg (fun z : Marked I T G => (FreeGroup.lift z.val).range) e).trans (image_eq Q y)))
    subst Q
    have z : x=y := Subtype.ext (funext fun i => embed_inj P (congrArg (fun z : Marked I T G => z.val i) e))
    rw [z]
  rintro ⟨y,h⟩
  let P : Copies T G := ⟨(FreeGroup.lift y).range,h⟩
  let f := P.property.some.symm.toMonoidHom.comp (FreeGroup.lift y).rangeRestrict
  let x (i : I) := f (FreeGroup.of i)
  have ex : FreeGroup.lift x = f := FreeGroup.ext_hom _ _ (by simp [x])
  have sx : Function.Surjective (FreeGroup.lift x) := by
    rw [ex]; exact P.property.some.symm.surjective.comp (FreeGroup.lift y).rangeRestrict_surjective
  refine ⟨(P,⟨x,sx⟩),Subtype.ext (funext fun i => ?_)⟩
  change (P.property.some (P.property.some.symm (_ : P.val))).val = y i
  rw [MulEquiv.apply_symm_apply]
  exact FreeGroup.lift_apply_of

def Profiles (n : ℕ) (G H : Type) [Group G] [Group H] :=
  ∀ (T : Type) [Group T] [Finite T], Nonempty (Gen (Fin n) T) →
    Nat.card (Copies T G) = Nat.card (Copies T H)

theorem profile {n : ℕ} (e : (Fin n → G) ≃ (Fin n → H)) (h : ∀ x, Same x (e x)) :
    Profiles n G H := by
  intro T i j k
  let d : Marked (Fin n) T G ≃ Marked (Fin n) T H := Equiv.subtypeEquiv e fun x => by
    obtain ⟨f⟩ := same_range x _ (h x)
    exact ⟨fun ⟨a⟩ => ⟨a.trans f⟩,fun ⟨a⟩ => ⟨a.trans f.symm⟩⟩
  let g (A : Type) [Group A] : Copies T A × Gen (Fin n) T ≃ Marked (Fin n) T A :=
    Equiv.ofBijective _ put_bij
  have eq := Nat.card_congr (((g G).trans d).trans (g H).symm)
  rw [Nat.card_prod,Nat.card_prod] at eq
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos eq

def Witness (n l : ℕ) :=
  ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
    Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧
    Profiles n G H ∧ ∃ e : (Fin n → G) ≃ (Fin n → H), ∀ x, Same x (e x)

attribute [local instance] ZMod.algebra
theorem make {n : ℕ} (hn : 3 ≤ n) (r : ℕ) : Witness n (2*n+1+r) := by
  suffices hh : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], Fintype.card K = 2^n → Witness n (2*n+1+r) by
    let _ := Fintype.ofFinite (GaloisField 2 n)
    apply hh (GaloisField 2 n)
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n (by omega)
  intro K i j k size
  have dim : Module.finrank F K = n := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    have := Module.card_eq_pow_finrank (K := F) (V := K)
    rwa [ZMod.card,size,eq_comm] at this
  obtain ⟨a,ha,p⟩ := primitive K
  have low := hn.trans dim.ge
  obtain ⟨e,he⟩ := matching (I := Fin n) a a⁻¹ (p.ne low) (p.inverse.ne low)
    (by rw [p.degree,dim,Fintype.card_fin]) (by rw [p.inverse.degree,dim,Fintype.card_fin])
  let D := Multiplicative (Fin r → F)
  have d : ∀ v : D, v*v = 1 := fun v => congrArg Multiplicative.ofAdd
    (funext fun j => CharTwo.add_self_eq_zero (Multiplicative.toAdd v j))
  have card (b : K) : Fintype.card (Box b × D) = 2^(2*n+1+r) := by
    have cs : Fintype.card D = 2^r := by
      rw [Fintype.card_congr (Multiplicative.toAdd : D ≃ (Fin r → F))]
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [Fintype.card_prod,Fintype.card_congr (boxEquiv b),Fintype.card_prod,Fintype.card_prod,
      size,ZMod.card,cs,two_mul,pow_add,pow_add,pow_add]
    ring
  obtain ⟨t,ht⟩ := times D e he
  exact ⟨_,_,_,_,_,_,card a,card a⁻¹,⟨distinct p ha low d⟩,profile t ht,t,ht⟩

theorem binary (l : ℕ) (h : 7 ≤ l) : Witness ((l-1)/2) l := by
  have k := make (n := (l-1)/2) (by omega) ((l-1)%2)
  rwa [show 2*((l-1)/2)+1+(l-1)%2=l by omega] at k
end TwoProfiles
