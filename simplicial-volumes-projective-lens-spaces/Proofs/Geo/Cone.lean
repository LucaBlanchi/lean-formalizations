module

public import Proofs.Geo.Push
public import Proofs.Geo.Evaluate

/-! Coning singular simplices along a contraction of the region that contains them. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

structure Contraction (U : Set X) where
  center : X
  mem : center ∈ U
  f : I × X → X
  cont : ContinuousOn f (Set.univ ×ˢ U)
  into : ∀ t, ∀ x ∈ U, f (t,x) ∈ U
  start : ∀ x ∈ U, f (0,x) = x
  stop : ∀ x ∈ U, f (1,x) = center

namespace Contraction
variable (H : Contraction U)

lemma descend [NeZero m] (x : Sing X m) (h : Within U x) :
    ∃ y : Sing X (m+1), ∀ t z, run y (join t z) = H.f (t,run x z) := by
  let g : I × Body m → X := fun p => H.f (p.1,run x p.2)
  have hc : Continuous g := H.cont.comp_continuous
    (continuous_fst.prodMk ((run x).continuous.comp continuous_snd)) (fun p => ⟨trivial,h _⟩)
  have fiber (p q : I × Body m)
      (e : Function.uncurry join p = Function.uncurry join q) : g p = g q := by
    rcases p with ⟨t,a⟩
    rcases q with ⟨s,b⟩
    obtain ⟨rfl,f⟩ := join_det e
    rcases f with rfl|rfl
    · exact (H.stop _ (h a)).trans (H.stop _ (h b)).symm
    rfl
  let r (z : Body (m+1)) := (join_surj m z).choose
  have e : (g ∘ r) ∘ Function.uncurry join = g := by
    funext p
    exact fiber _ p (join_surj m _).choose_spec
  have c : Continuous (g ∘ r) := (join_quotient m).continuous_iff.mpr (by rw [e];exact hc)
  refine ⟨run.symm ⟨_,c⟩,fun t z => ?_⟩
  rw [Equiv.apply_symm_apply]
  exact congr_fun e (t,z)


def raise : {m : ℕ} → (x : Sing X m) → Within U x → Sing X (m+1)
  | 0,_,_ => ContinuousMap.const _ H.center
  | _+1,x,h => (H.descend x h).choose

lemma run_raise (x : Sing X m) (h : Within U x) (t : I) (z : Body m) :
    run (H.raise x h) (join t z) = H.f (t,run x z) := by
  cases m with
  | zero => exact isEmptyElim z
  | succ m => exact (H.descend x h).choose_spec _ _


lemma within_raise (x : Sing X m) (h : Within U x) : Within U (H.raise x h) := by
  cases m with
  | zero => exact fun _ => H.mem
  | succ m =>
    intro t
    obtain ⟨⟨s,z⟩,rfl⟩ := join_surj (m+1) t
    rw [Function.uncurry,H.run_raise]
    exact H.into _ _ (h z)

lemma face_zero (x : Sing X m) (h : Within U x) : face 0 (H.raise x h) = x := by
  apply run.injective
  apply ContinuousMap.ext
  intro t
  rw [run_face,ContinuousMap.comp_apply,facet_zero,H.run_raise,H.start _ (h t)]


lemma face_step (x : Sing X (m+1)) (h : Within U x) (i : Fin (m+1)) :
    face i.succ (H.raise x h) = H.raise (face i x) (h.face i) := by
  apply run.injective
  apply ContinuousMap.ext
  intro t
  cases m with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [run_face,ContinuousMap.comp_apply,show (0:Fin 1).succ = 1 from rfl,facet_end,H.run_raise,
      H.stop _ (h t)]
    rfl
  | succ m =>
    obtain ⟨⟨s,z⟩,rfl⟩ := join_surj (m+1) t
    rw [Function.uncurry,run_face,ContinuousMap.comp_apply,facet_join,H.run_raise,H.run_raise,run_face]
    rfl

def cone : Sc A X m →ₗ[A] Sc A X (m+1) :=
  applyCell fun x => if h : Within U x then cell (H.raise x h) else 0

lemma cone_cell (x : Sing X m) (h : Within U x) :
    H.cone (A:=A) (cell x) = cell (H.raise x h) := by rw [cone,applyCell_cell,dite_eq_left h]

lemma inside_cone {c : Sc A X m} (h : Inside U c) : Inside U (H.cone c) := by
  refine h.map (f:=H.cone) fun x hx => ?_
  rw [H.cone_cell _ hx]
  exact carries_cell (H.within_raise _ hx)


lemma bd_cone {c : Sc A X (m+1)} (h : Inside U c) : bd (H.cone c) = c - H.cone (bd c) := by
  refine h.ext (f:=bd.comp H.cone) (g:=LinearMap.id - H.cone.comp bd) fun x t => ?_
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    H.cone_cell _ t,bd_cell,bd_cell,Fin.sum_univ_succ,H.face_zero,map_sum]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    sum_neg_distrib,sub_eq_add_neg]
  congr 2
  exact sum_congr rfl fun i _ => by rw [H.face_step,map_smul,H.cone_cell _ (t.face i)]

lemma bd_cone_zero {c : Sc A X 0} (h : Inside U c) : bd (H.cone c) = c := by
  refine h.ext (f:=bd.comp H.cone) (g:=LinearMap.id) fun x t => ?_
  rw [LinearMap.comp_apply,LinearMap.id_apply,H.cone_cell _ t,bd_cell]
  simp [H.face_zero _ t]

include H

lemma high : High A U m := by
  intro c hc e
  refine ⟨_,H.inside_cone hc,?_⟩
  cases m with
  | zero => exact H.bd_cone_zero hc
  | succ m =>
    change bd c = 0 at e
    rw [H.bd_cone hc,e,map_zero,sub_zero]

end Contraction
end CyclicBar.Geo
