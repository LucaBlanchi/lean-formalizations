module
public import Proofs.Relations
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra

variable {I : Type}
abbrev Raw (I K : Type) := (I → K) × (I → K)
abbrev Others (j : I) := {i : I // i ≠ j}
abbrev Parts (j : I) (K : Type) := (Others j → K) × K × (I → K)

def pad (j : I) (d : Others j → K) (i : I) : K := if h : i ≠ j then d ⟨i,h⟩ else 0

def splitAt (s : I → F) (j : I) (h : s j = 1) : Parts j K ≃ Raw I K where
  toFun p := (fun i => pad j p.1 i + s i • p.2.1,fun i => p.2.2 i + s i • pair (pad j p.1 i) p.2.1)
  invFun v := (fun i => v.1 i - s i • v.1 j, v.1 j,
    fun i => v.2 i - s i • pair (v.1 i - s i • v.1 j) (v.1 j))
  left_inv p := by
    apply Prod.ext
    · funext i; simp [pad,h,i.property]
    apply Prod.ext
    · simp [pad,h]
    funext i; simp [pad,h]
  right_inv v := by
    ext i <;> by_cases k : i = j <;> simp [k,pad,h]

def raw (a : K) (s : I → F) (v : Raw I K) (i : I) : Box a := ⟨v.1 i,v.2 i,s i⟩

def encode (a : K) : ((I → F) × Raw I K) ≃ (I → Box a) where
  toFun u := raw a u.1 u.2
  invFun g := (fun i => (g i).s,fun i => (g i).x,fun i => (g i).z)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]

theorem pivot (a b : K) (ha : 1+a ≠ 0) (hb : 1+b ≠ 0)
    (s : I → F) (j : I) (h : s j = 1)
    (da : Fintype.card I ≤ (minpoly F a).natDegree)
    (db : Fintype.card I ≤ (minpoly F b).natDegree) :
    ∃ e : Raw I K ≃ Raw I K, ∀ x, Same (raw a s x) (raw b s (e x)) := by
  have hc : Fintype.card (Others j) < Fintype.card I := by
    apply Fintype.card_lt_of_injective_not_surjective (fun i : Others j => i.val) Subtype.val_injective
    intro w
    obtain ⟨i,e⟩ := w j
    exact i.property e
  obtain ⟨e,he⟩ := match_vectors a b (hc.trans_le da) (hc.trans_le db)
  choose S hs using he
  choose R _ hr using fun x => refinement (S x)
  let m (x : Others j → K) := ((Equiv.mulLeft₀ (1+a) ha).trans
    (S x).toEquiv).trans (Equiv.mulLeft₀ (1+b) hb).symm
  have hm (x : Others j → K) (u : K) : S x ((1+a)*u) = (1+b)*m x u := by
    change _ = (Equiv.mulLeft₀ (1+b) hb) ((Equiv.mulLeft₀ (1+b) hb).symm _)
    rw [Equiv.apply_symm_apply]; rfl
  let r (x : Others j → K) : (I → K) ≃ (I → K) := Equiv.piCongrRight fun i =>
    (S x).toEquiv.trans (Equiv.addRight (R x (pad j x i)))
  let E := Equiv.prodShear e fun x => Equiv.prodCongr (m x) (r x)
  let D := splitAt (K := K) s j h
  refine ⟨(D.symm.trans E).trans D,fun y => ?_⟩
  obtain ⟨⟨x,u,z⟩,rfl⟩ := D.surjective y
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  apply same_of_local _ _ (liftChart a b u (m x u) (S x) (R x))
  intro i g
  have w : S x (pad j x i) = pad j (e x) i ∧
      S x (a*pad j x i) = b*pad j (e x) i := by
    by_cases c : i ≠ j
    · simpa [pad,c] using hs x ⟨i,c⟩
    simp [pad,c]
  have z' := local_mul a b u _ (S x) _ (hr x) (hm x u) (pad j x i) (z i)
    (s i) (by rw [w.1,w.2]) g
  rw [w.1] at z'
  exact z'

theorem matching (a b : K) (ha : 1+a ≠ 0) (hb : 1+b ≠ 0)
    (da : Fintype.card I ≤ (minpoly F a).natDegree)
    (db : Fintype.card I ≤ (minpoly F b).natDegree) :
    ∃ E : (I → Box a) ≃ (I → Box b), ∀ x, Same x (E x) := by
  have main (s : I → F) : ∃ e : Raw I K ≃ Raw I K, ∀ x, Same (raw a s x) (raw b s (e x)) := by
    by_cases h : ∃ i, s i = 1
    · obtain ⟨j,hj⟩ := h; exact pivot a b ha hb s j hj da db
    have e : s = 0 := funext fun i => (bit (s i)).resolve_right fun z => h ⟨i,z⟩
    subst s
    refine ⟨Equiv.refl _,fun x => ?_⟩
    simpa [coord] using! same_zero a b x.1 x.2
  choose e he using main
  refine ⟨((encode a).symm.trans (Equiv.prodShear (Equiv.refl _) e)).trans (encode b),fun x => ?_⟩
  obtain ⟨⟨s,v⟩,rfl⟩ := (encode a).surjective x
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact he s v
end TwoProfiles
