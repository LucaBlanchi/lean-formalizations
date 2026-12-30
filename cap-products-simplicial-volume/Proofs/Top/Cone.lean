module

public import Proofs.Top.Push
public import Proofs.Top.Evaluate

/-! Coning singular simplices along a contraction of the region that contains them. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

structure Contraction (U : Set X) where
  center : X
  f : I × X → X
  cont : ContinuousOn f (Set.univ ×ˢ U)
  into : ∀ t, ∀ x ∈ U, f (t,x) ∈ U
  start : ∀ x ∈ U, f (0,x) = x
  stop : ∀ x ∈ U, f (1,x) = center

namespace Contraction
variable (H : Contraction U)

lemma descend (x : Sing X m) (h : Within U x) :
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

def raise (x : Sing X m) (h : Within U x) := (H.descend x h).choose

lemma run_raise (x : Sing X m) (h : Within U x) (t : I) (z : Body m) :
    run (H.raise x h) (join t z) = H.f (t,run x z) := (H.descend x h).choose_spec _ _

lemma within_raise (x : Sing X m) (h : Within U x) : Within U (H.raise x h) := by
  intro t
  obtain ⟨⟨s,z⟩,rfl⟩ := join_surj m t
  rw [Function.uncurry,H.run_raise]
  exact H.into _ _ (h z)

lemma face_zero (x : Sing X m) (h : Within U x) : face 0 (H.raise x h) = x := by
  apply run.injective
  apply ContinuousMap.ext
  intro t
  rw [run_face,ContinuousMap.comp_apply,facet_zero,H.run_raise,H.start _ (h t)]

lemma face_step (x : Sing X (m+1)) (h : Within U x) (i : ℕ) :
    face (i+1) (H.raise x h) = H.raise (face i x) (h.face i) := by
  apply run.injective
  apply ContinuousMap.ext
  intro t
  obtain ⟨⟨s,z⟩,rfl⟩ := join_surj m t
  rw [Function.uncurry,run_face,ContinuousMap.comp_apply,facet_join,H.run_raise,H.run_raise,run_face]
  rfl

def vertex : Sing X 0 := run.symm (ContinuousMap.const _ H.center)

lemma face_end (x : Sing X 0) (h : Within U x) :
    face 1 (H.raise x h) = H.vertex := by
  apply run.injective
  apply ContinuousMap.ext
  intro t
  rw [run_face,ContinuousMap.comp_apply,facet_end,H.run_raise,H.stop _ (h t),vertex,
    Equiv.apply_symm_apply]
  rfl

def cone : Sc X m →ₗ[F] Sc X (m+1) :=
  applyCell fun x => if h : Within U x then cell (H.raise x h) else 0

lemma cone_cell (x : Sing X m) (h : Within U x) :
    H.cone (cell x) = cell (H.raise x h) := by rw [cone,applyCell_cell,dite_eq_left h]

lemma inside_cone {c : Sc X m} (h : Inside U c) : Inside U (H.cone c) := by
  refine h.map (f:=H.cone) fun x hx => ?_
  rw [H.cone_cell _ hx]
  exact carries_cell (H.within_raise _ hx)

lemma bd_cone {c : Sc X (m+1)} (h : Inside U c) : bd (H.cone c) = c + H.cone (bd c) := by
  refine h.ext (f:=bd.comp H.cone) (g:=LinearMap.id + H.cone.comp bd) fun x t => ?_
  rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,LinearMap.comp_apply,
    H.cone_cell _ t,bd_cell,bd_cell,sum_range_succ',H.face_zero,map_sum,add_comm _ (cell x)]
  congr 1
  exact sum_congr rfl fun i _ => by rw [H.face_step,H.cone_cell _ (t.face i)]

lemma bd_cone_zero {c : Sc X 0} (h : Inside U c) :
    bd (H.cone c) = c + aug c • cell H.vertex := by
  refine h.ext (f:=bd.comp H.cone) (g:=LinearMap.id + aug.smulRight (cell H.vertex)) fun x t => ?_
  rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    H.cone_cell _ t,bd_cell,aug_cell,one_smul,sum_range_succ,sum_range_succ,sum_range_zero,
    zero_add,H.face_zero,H.face_end]

include H

lemma high : High U (m+1) := by
  intro c hc e
  change bd c = 0 at e
  exact ⟨_,H.inside_cone hc,by rw [H.bd_cone hc,e,map_zero,add_zero]⟩

lemma fill_zero {c : Sc X 0} (hc : Inside U c) (e : aug c = 0) : Fills U c :=
  ⟨_,H.inside_cone hc,by rw [H.bd_cone_zero hc,e,zero_smul,add_zero]⟩

lemma thin : Thin U 0 := by
  intro c b hc hb _ _
  have f : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases f (aug c) with e|e
  · exact .inl (H.fill_zero hc e)
  rcases f (aug b) with r|r
  · exact .inr (.inl (H.fill_zero hb r))
  exact .inr (.inr (H.fill_zero (hc.add hb) (by rw [map_add,e,r,twice])))

end Contraction

end CapVolume.Top
