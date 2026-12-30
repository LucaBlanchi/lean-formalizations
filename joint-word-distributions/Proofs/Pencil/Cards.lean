module
public import Proofs.Pencil.IsoMaps
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def pull (f : W →ₗ[K] V) (A : Form K V) : Form K W :=
  ⟨LinearMap.BilinForm.comp A.val f f, fun x => alt A (f x)⟩

@[simp] theorem eval_pull (f : W →ₗ[K] V) (A : Form K V) (x y : W) :
    (pull f A).val x y = A.val (f x) (f y) := rfl

def pullEquiv (e : W ≃ₗ[K] V) : Form K V ≃ Form K W where
  toFun := pull e.toLinearMap
  invFun := pull e.symm.toLinearMap
  left_inv A := by ext; simp
  right_inv A := by ext; simp

def grow (l : Dual K V) (A : Form K V) : Form K (K × V) :=
  ⟨LinearMap.mk₂ K (fun x y : K × V => x.1*l y.2 - y.1*l x.2 + A.val x.2 y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring),fun x => by simp [alt]⟩

def expand (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Dual K V × Form K V ≃ Form K (K × V) where
  toFun a := grow a.1 a.2
  invFun A := ((A.val (1,0)).comp (LinearMap.inr _ _ _),pull (LinearMap.inr _ _ _) A)
  left_inv a := by ext <;> simp [grow]
  right_inv A := by
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨a,x⟩
    apply LinearMap.ext
    rintro ⟨b,y⟩
    simp only [grow,LinearMap.mk₂_apply,LinearMap.comp_apply,eval_pull,LinearMap.inr_apply]
    have he (r : K) (z : V) : (r,z) = r • ((1:K),(0:V)) + (0,z) := by ext <;> simp
    conv_rhs => rw [he a x,he b y]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt,
      skew A (1,0) (0,x)]
    ring


theorem card_space (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite K]
    [FiniteDimensional K V] : Nat.card V = Nat.card K ^ finrank K V := by
  let := Fintype.ofFinite K
  let := Module.finite_of_finite K (M := V)
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K)]

theorem card_hom (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Finite K] [FiniteDimensional K V] [FiniteDimensional K W] :
    Nat.card (V →ₗ[K] W) = Nat.card K ^ (finrank K V * finrank K W) := by
  rw [card_space K,finrank_linearMap K K V W]

theorem rank_dual (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : finrank K (Dual K V) = finrank K V :=
  finrank_linearMap_self K K V

theorem form_card (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite K]
    [FiniteDimensional K V] (n : ℕ) (hn : finrank K V = n) :
    Nat.card (Form K V) = Nat.card K ^ n.choose 2 := by
  induction n generalizing V with
  | zero =>
    have := finrank_zero_iff.mp hn
    have : Subsingleton (Form K V) := by
      refine ⟨fun A B => ?_⟩
      ext x y
      rw [Subsingleton.elim x 0,map_zero,map_zero]
    rw [show Nat.choose 0 2 = 0 by decide,pow_zero]; exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  | succ n ih =>
    let U := Fin n → K
    have he : finrank K U = n := by simp [U]
    let e := LinearEquiv.ofFinrankEq (R := K) (K × U) V (by rw [finrank_prod,finrank_self,he,hn];omega)
    rw [Nat.card_congr (pullEquiv e),Nat.card_congr (expand K U).symm,Nat.card_prod,ih U he,
      card_space K (Dual K U),rank_dual,he,Nat.choose_succ_succ]
    simp [pow_add]

end WordTests.Pencil
