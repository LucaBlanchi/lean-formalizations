module

public import Proofs.PencilRight

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

lemma of_right [Finite D] [Finite T] {A B : Act D} (h : ∀ (r : D →* T) (C : Ab T),
    A.right r C = B.right r C) : hR A.Split T = hR B.Split T := by
  let _ := Fintype.ofFinite (D →* T)
  let _ := Fintype.ofFinite (Ab T)
  rw [hR,hR,card_sum (A.image (T := T)),card_sum (B.image (T := T))]
  apply Finset.sum_congr rfl
  intro S _
  apply exact_counts (A.image (T := T)) (B.image (T := T))
  intro C
  rw [show Nat.card {x // A.image x ≤ C} = _ from A.right_count C,
    show Nat.card {x // B.image x ≤ C} = _ from B.right_count C]
  exact Finset.sum_congr rfl fun r _ => h r C

lemma of_left [Finite D] [Finite T] {A B : Act D} (h : ∀ r : T →* D,
    A.left r = B.left r) : hL A.Split T = hL B.Split T := by
  let _ := Fintype.ofFinite (T →* D)
  rw [Act.left_count,Act.left_count]
  exact Finset.sum_congr rfl fun r _ => h r

lemma right_all [Finite T] [Finite P] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (x y : Degree p n K) (t : P →* D) (ht : Function.Surjective t)
    (r : P →* T) (B : Ab T) (hT : ¬Nat.card A.V * Nat.card D ∣ Nat.card T) :
    ((A.action x.val).restrict t).right r B = ((A.action y.val).restrict t).right r B := by
  have e : n-1+1 = finrank (ZMod p) K := by omega
  have hx : n-1 < (minpoly (ZMod p) x.val).natDegree := by rw [x.property]; omega
  have hy : n-1 < (minpoly (ZMod p) y.val).natDegree := by rw [y.property]; omega
  exact le_antisymm (A.right_le (full_degree hn x) t ht r B hT
    (dual_match (exists_match e _ _ hx hy).some).some)
    (A.right_le (full_degree hn y) t ht r B hT
      (dual_match (exists_match e _ _ hy hx).some).some)

lemma right_direct [Finite T] [Finite D] [Fintype K] (hn : 2 ≤ n)
    (h : finrank (ZMod p) K = n) (x y : Degree p n K)
    (hT : ¬Nat.card A.V * Nat.card D ∣ Nat.card T) :
    hR (A.action x.val).Split T = hR (A.action y.val).Split T :=
  of_right fun r B => A.right_all hn h x y (MonoidHom.id D) Function.surjective_id r B hT

def plane_split [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (a : K) :
    ((plane p K).action a).Split ≃* Planes.H p a where
  toFun x := ⟨x.left.toAdd.1,x.left.toAdd.2,x.right⟩
  invFun x := ⟨Multiplicative.ofAdd (x.u,x.v),x.d⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply Planes.H.ext
    · change _ + (_ + 0) = _; rw [add_zero]; rfl
    · exact (add_assoc _ _ _).symm
    · rfl

lemma plane_left [Finite T] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (x y : Degree p n K) (ht : ¬p^(Planes.H.threshold p n) ∣ Nat.card T)
    (q : T →* Planes.D p) :
    ((plane p K).action x.val).left q = ((plane p K).action y.val).left q := by
  have eq (a : K) : ((plane p K).action a).left q = Nat.card (Planes.H.Lifts a q) := by
    let M := (plane p K).action a
    refine (Nat.card_congr (M.left_equiv q).symm).trans (Nat.card_congr
      (Equiv.subtypeEquiv (hom_congr (MulEquiv.refl T) (plane_split p a)) ?_))
    intro f
    exact ⟨fun h t => DFunLike.congr_fun h t,fun h => MonoidHom.ext h⟩
  rw [eq,eq,Planes.H.lifts hn h x y ht]

lemma plane_right [Finite T] [Fintype K] (hn : 2 ≤ n) (h : finrank (ZMod p) K = n)
    (x y : Degree p n K) (ht : ¬p^(2*n+2) ∣ Nat.card T) :
    hR (Planes.H p x.val) T = hR (Planes.H p y.val) T := by
  rw [← hR_congr (plane_split p x.val) (MulEquiv.refl T),
    ← hR_congr (plane_split p y.val) (MulEquiv.refl T)]
  apply (plane p K).right_direct hn h x y
  have hk : Nat.card K = p^n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,h]
  rw [← Planes.H.card hk x.val,← Nat.card_congr (plane_split p x.val).toEquiv,
    SemidirectProduct.card] at ht
  exact ht

end Pencil
end TwoProfiles.Families
