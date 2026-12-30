module
public import Proofs.Pencil.Symplectic
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev Three (K : Type) := Fin 3 → K

def liftForm (D : Form K V) (f : Three K →ₗ[K] V) :=
  pull (f.coprod LinearMap.id) D

theorem lift_large (D : Form K V) (f : Three K →ₗ[K] V) : ¬ Small (liftForm D f) := by
  rintro ⟨g,hg⟩
  let j : Three K →ₗ[K] Three K × V := LinearMap.prod LinearMap.id (-f)
  have he : Function.Injective (g.comp j) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    have hu : j x = 0 := hg _ ((rad_iff _ _).mpr (by simp [liftForm,j])) h
    exact congrArg Prod.fst hu
  simpa [Three] using LinearMap.finrank_le_finrank_of_injective he

theorem lift_unique {D E : Form K V} (hd : GoodForm D) {f g : Three K →ₗ[K] V}
    (h : liftForm D f = liftForm E g) : D = E ∧ f = g := by
  have he (x y : Three K × V) := congrArg (fun Z => Z.val x y) h
  have de : D = E := by
    ext x y
    simpa [liftForm] using he (0,x) (0,y)
  subst E
  refine ⟨rfl,LinearMap.ext fun x => hd (LinearMap.ext fun y => ?_)⟩
  simpa [liftForm] using he (x,0) (0,y)

def defective (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  num (fun D : Form K V => ¬ Small D)

theorem graph_bound [Finite K] [Finite W] (T : W ≃ₗ[K] Three K × V) :
    num (GoodForm (K := K) (V := V)) * Nat.card (Three K →ₗ[K] V) ≤ defective K W := by
  unfold defective num
  rw [← Nat.card_prod]
  let g (x : {D : Form K V // GoodForm D} × (Three K →ₗ[K] V)) :
      {D : Form K W // ¬ Small D} :=
    ⟨pull T.toLinearMap (liftForm x.1.val x.2),fun h => lift_large _ _ (by
      have hh := h.pullback T.symm
      rw [show pull T.symm.toLinearMap (pull T.toLinearMap (liftForm x.1.val x.2)) =
        liftForm x.1.val x.2 from (pullEquiv T).left_inv _] at hh
      exact hh)⟩
  refine Nat.card_le_card_of_injective g ?_
  intro x y he
  have hi := lift_unique x.1.property ((pullEquiv T).injective (congrArg Subtype.val he))
  exact Prod.ext (Subtype.ext hi.1) hi.2

theorem plus_three (d : ℕ) : (d+3).choose 2 = d.choose 2 + 3*d+3 := by
  have := twice_choose (d+3)
  have := twice_choose d
  nlinarith

theorem defect_lower [Finite K] {r : ℕ} (hr : 1 ≤ r) :
    (Nat.card K - (2*r-2)) * Nat.card (Form K (Space K r)) ≤
      Nat.card K^4 * defective K (Space K r) := by
  let E := Fin (r-1) → K
  let Y := E × Dual K E
  let : Finite Y := Module.finite_of_finite K
  have hY : finrank K Y = 2*r-2 := by simp [Y,finrank_prod,E]; omega
  have ht : finrank K (Three K) = 3 := by simp [Three]
  let T := LinearEquiv.ofFinrankEq (R := K) (Space K r) (Three K × Y)
    (by rw [space_dim,finrank_prod,ht,hY]; omega)
  have hf := form_bound (standard K E) standard_good
  change (Nat.card K - finrank K Y) * Nat.card (Form K Y) ≤ _ at hf
  rw [form_card K Y _ hY,hY] at hf
  have hg := graph_bound T
  rw [card_hom K (Three K) Y,ht,hY] at hg
  apply le_trans _ (Nat.mul_le_mul_left _ hg)
  rw [form_card K _ _ (space_dim K r),show 2*r+1 = (2*r-2)+3 by omega,plus_three,pow_add,pow_add]
  convert Nat.mul_le_mul_right (Nat.card K ^ (3*(2*r-2)) * Nat.card K ^ 3) hf using 1 <;> ring

end WordTests.Pencil
