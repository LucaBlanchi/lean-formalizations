module

public import Proofs.Split
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public noncomputable section

namespace TwoProfiles.Tests

variable {m n : ℕ} {G H Q T : Type} [Group G] [Group H] [Group Q] [Group T]
open Finset

abbrev Pr (m : ℕ) := ↥m.primeFactors

def Smooth (m n : ℕ) := 0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ m

lemma smooth_of_killed [Finite G] (h : ∀ x : G, x^m = 1) : Smooth m (Nat.card G) := by
  refine ⟨Nat.card_pos,fun p hp hd => ?_⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [← hx]
  exact orderOf_dvd_of_pow_eq_one (h x)

lemma Smooth.expand (h : Smooth m n) (hm : m ≠ 0) :
    n = ∏ p : Pr m, p.val ^ n.factorization p.val := by
  have hs : n.primeFactors ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h1,h.2 p h1 h2,hm⟩
  let f (p : ℕ) := p ^ n.factorization p
  have he (k : ℕ) : (∏ p : Pr k, f p.val) = ∏ p ∈ k.primeFactors, f p :=
    prod_attach k.primeFactors f
  apply (Nat.prod_primeFactors_coe_pow_factorization h.1.ne').trans
  apply (he n).trans
  apply Eq.trans _ (he m).symm
  apply prod_subset hs
  intro p hp hn
  have hd : ¬ p ∣ n := fun hd =>
    hn (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,h.1.ne'⟩)
  simp [f,Nat.factorization_eq_zero_of_not_dvd hd]

def hom_congr (e : G ≃* H) {D E : Type} [Group D] [Group E] (r : D ≃* E) :
    (G →* D) ≃ (H →* E) where
  toFun f := r.toMonoidHom.comp (f.comp e.symm.toMonoidHom)
  invFun f := r.symm.toMonoidHom.comp (f.comp e.toMonoidHom)
  left_inv f := by ext; simp
  right_inv f := by ext; simp

lemma hL_congr (e : G ≃* H) {D E : Type} [Group D] [Group E] (r : D ≃* E) :
    hL G D = hL H E := Nat.card_congr (hom_congr r e)

lemma hR_congr (e : G ≃* H) {D E : Type} [Group D] [Group E] (r : D ≃* E) :
    hR G D = hR H E := Nat.card_congr (hom_congr e r)

namespace Act
variable (A : Act Q) (r : T →* Q)

def crossed : Subgroup (T → A) where
  carrier := {u | ∀ x y, u (x*y) = u x * A.ρ (r x) (u y)}
  one_mem' := by
    intro x y
    simp
  mul_mem' {u v} hu hv := by
    intro x y
    simp only [Pi.mul_apply, hu x y, hv x y,map_mul]
    exact mul_mul_mul_comm ..
  inv_mem' {u} hu := by
    intro x y
    simp only [Pi.inv_apply, hu x y,map_inv,mul_inv_rev,mul_comm]

def left (A : Act Q) (r : T →* Q) := Nat.card (A.crossed r)

theorem left_smooth [Finite T] (h : A.Killed m) : Smooth m (A.left r) := by
  apply smooth_of_killed (G := A.crossed r)
  intro x
  apply Subtype.ext
  exact funext fun t => h (x.val t)

def left_equiv : {f : T →* A.Split // SemidirectProduct.rightHom.comp f = r} ≃ A.crossed r where
  toFun f := ⟨fun x => (f.val x).left, by
    intro x y
    change (f.val (x*y)).left = _
    rw [map_mul,SemidirectProduct.mul_left,
      show (f.val x).right = r x from DFunLike.congr_fun f.2 x]⟩
  invFun x := ⟨{
    toFun t := ⟨x.val t,r t⟩
    map_one' := SemidirectProduct.ext (Ext.crossed_one r x.val x.2) (map_one r)
    map_mul' t s := SemidirectProduct.ext (x.2 t s) (map_mul r t s) },
    MonoidHom.ext fun _ => rfl⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => SemidirectProduct.ext rfl
    (DFunLike.congr_fun f.2 x).symm)
  right_inv x := rfl

theorem left_count [Finite T] [Finite Q] [Fintype (T →* Q)] :
    hL A.Split T = ∑ r : T →* Q, A.left r := by
  rw [hL,card_sum (fun f : T →* A.Split => SemidirectProduct.rightHom.comp f)]
  exact sum_congr rfl fun r _ => Nat.card_congr (A.left_equiv r)

variable {ι : Type} [Fintype ι] (U : ι → Act Q)

theorem left_pi : (pi U).left r = ∏ i, (U i).left r := by
  unfold left
  rw [← Nat.card_pi]
  apply Nat.card_congr
  exact {
    toFun x i := ⟨fun t => x.val t i,fun t s => congrFun (x.2 t s) i⟩
    invFun y := ⟨fun t i => (y i).val t,fun t s => funext fun i => (y i).2 t s⟩
    left_inv _ := rfl
    right_inv _ := rfl }

lemma left_iso {B : Act Q} (e : A ≃* B) (he : A.Respects B e) :
    A.left r = B.left r := by
  apply Nat.card_congr
  exact {
    toFun x := ⟨fun t => e (x.val t),fun t s => by dsimp only; rw [x.2 t s,map_mul,he]⟩
    invFun y := ⟨fun t => e.symm (y.val t),fun t s => by dsimp only; rw [y.2 t s,map_mul,he.symm]⟩
    left_inv _ := Subtype.ext (funext fun _ => e.symm_apply_apply _)
    right_inv _ := Subtype.ext (funext fun _ => e.apply_symm_apply _) }

end Act
end TwoProfiles.Tests
