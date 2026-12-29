module

public import Proofs.FibreSum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers
open FreeGroup (of)
variable {A I K H Q : Type} [Field K] [Group H] [Group Q]

def evaluate (ρ : A → H) (f : A → H → K) :=
  FreeGroup.lift fun a => (⟨ρ a,f a⟩ : Lift K H)

lemma evaluate_of (ρ : A → H) (f : A → H → K) (a : A) :
    evaluate ρ f (of a) = ⟨ρ a,f a⟩ := FreeGroup.lift_apply_of

lemma evaluation (ρ : A → H) (f : A → H → K) (w : FreeGroup A) :
    (evaluate ρ f w).base = FreeGroup.lift ρ w := by
  have he : (Lift.down K H).comp (evaluate ρ f) = FreeGroup.lift ρ := by
    ext a : 1; rw [MonoidHom.comp_apply,evaluate_of,FreeGroup.lift_apply_of]; rfl
  exact DFunLike.congr_fun he _

lemma fibre_zero (ρ : A → H) (w : FreeGroup A) :
    (evaluate ρ (0 : A → H → K) w).fibre = 0 := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; rfl
  | of a => rw [evaluate_of]; rfl
  | inv_of a h => ext; simp [h]
  | mul a b ha hb => ext; simp [ha,hb]

def jac (K : Type) [Field K] (ρ : A → H) (w : I → FreeGroup A) :
    (A → H → K) →ₗ[K] (I → H → K) where
  toFun f i := (evaluate ρ f (w i)).fibre
  map_add' f g := by
    funext i q
    change (evaluate ρ (f+g) (w i)).fibre q = (evaluate ρ f (w i)).fibre q + (evaluate ρ g (w i)).fibre q
    generalize w i = x
    induction x using FreeGroup.induction_on generalizing q with
    | one => simp
    | of a => rw [evaluate_of,evaluate_of,evaluate_of]; rfl
    | inv_of a h => simp only [map_inv,Lift.fibre_inv,evaluation,h]; abel
    | mul a b ha hb => simp only [map_mul,Lift.fibre_mul,evaluation,ha,hb]; abel
  map_smul' c f := by
    funext i q
    change (evaluate ρ (c • f) (w i)).fibre q = c * (evaluate ρ f (w i)).fibre q
    generalize w i = x
    induction x using FreeGroup.induction_on generalizing q with
    | one => simp
    | of a => rw [evaluate_of,evaluate_of]; rfl
    | inv_of a h => simp only [map_inv,Lift.fibre_inv,evaluation,h,mul_neg]
    | mul a b ha hb => simp only [map_mul,Lift.fibre_mul,evaluation,ha,hb,mul_add]

variable (w : I → FreeGroup A) (π : PresentedGroup (Set.range w) →* H)

def marking : A → H := fun a => π (PresentedGroup.of a)

lemma from_marks : FreeGroup.lift (marking w π) = π.comp (PresentedGroup.mk _) := by
  ext a : 1
  rw [FreeGroup.lift_apply_of]; rfl

lemma descent (d : crossed K π) :
    (fun a => d.val (PresentedGroup.of a)) ∈ LinearMap.ker (jac K (marking w π) w) := by
  let f := fun a => d.val (PresentedGroup.of a)
  have he : evaluate (marking w π) f = (Lift.ofCrossed d).comp (PresentedGroup.mk _) := by
    ext a : 1
    rw [evaluate_of]; rfl
  rw [LinearMap.mem_ker]
  funext i
  change (evaluate (marking w π) f (w i)).fibre = 0
  rw [he,MonoidHom.comp_apply,PresentedGroup.one_of_mem (Set.mem_range_self _),map_one]
  rfl

def descend : crossed K π →ₗ[K] LinearMap.ker (jac K (marking w π) w) where
  toFun d := ⟨_,descent w π d⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma descent_equiv : Function.Bijective (descend (K:=K) w π) := by
  constructor
  · intro d e h
    have H : Lift.ofCrossed d = Lift.ofCrossed e := by
      apply PresentedGroup.ext
      intro a
      exact congrArg (Lift.mk _) (congrFun (congrArg Subtype.val h) a)
    exact Subtype.ext (funext fun x => congrArg Lift.fibre (DFunLike.congr_fun H x))
  intro f
  let g (a : A) : Lift K H := ⟨marking w π a,f.val a⟩
  have h : ∀ r ∈ Set.range w, FreeGroup.lift g r = 1 := by
    rintro _ ⟨i,rfl⟩
    change evaluate (marking w π) f.val (w i) = 1
    apply Lift.ext
    · rw [evaluation,from_marks,MonoidHom.comp_apply,
        PresentedGroup.one_of_mem (Set.mem_range_self _),map_one]; rfl
    · exact congrFun (LinearMap.mem_ker.mp f.property) i
  have he : (Lift.down K H).comp (PresentedGroup.toGroup h) = π := by
    apply PresentedGroup.ext
    intro a; rw [MonoidHom.comp_apply,PresentedGroup.toGroup.of]; rfl
  refine ⟨Lift.asCrossed _ he,Subtype.ext (funext fun a => ?_)⟩
  change (PresentedGroup.toGroup h (PresentedGroup.of a)).fibre = _
  rw [PresentedGroup.toGroup.of]

lemma betti [Fintype A] [Fintype I] [Fintype H] (K : Type) [Field K]
    (hs : Function.Surjective π) :
    bettiOne K π.ker + Fintype.card H +
        Module.finrank K (LinearMap.range (jac K (marking w π) w)) =
      Fintype.card A * Fintype.card H + 1 := by
  let E := LinearEquiv.ofBijective _ (descent_equiv (K:=K) w π)
  let J := shapiro K π hs
  have : Module.Finite K (crossed K π) := Module.Finite.equiv E.symm
  have : Module.Finite K (first K π.ker × (H → K)) := Module.Finite.equiv J
  have : Module.Finite K (first K π.ker) :=
    Module.Finite.of_surjective (LinearMap.fst K _ (H → K)) LinearMap.fst_surjective
  have e := J.finrank_eq.symm
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
    E.finrank_eq] at e
  have h := (jac K (marking w π) w).finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at h
  simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  unfold bettiOne
  omega

end PadicBetti.Power
