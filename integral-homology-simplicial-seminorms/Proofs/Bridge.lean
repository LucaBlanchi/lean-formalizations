module

public import Proofs.TorusLift

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Digits Bar
noncomputable section

variable {E K L : Type} [Group E] [Group K] [Group L]

structure Bridge (j : E →* K) where
  extension : CochainMap E K
  exactness : ∀ f ∈ Exact (bd E 2), extension.act 3 f ∈ Exact (bd K 2)
  restrict : ∀ n f w, extension.act n f (induced j n w) = f w

variable {i : E →* K}

def Bridge.up (p : Bridge i) : Exact (bd E 2) →ₗ[ℝ] Exact (bd K 2) :=
  ((p.extension.act 3).toLinearMap.comp (Exact (bd E 2)).subtype).codRestrict _
    (fun x => p.exactness _ x.property)

theorem Bridge.small (p : Bridge i) (f : Exact (bd E 2)) : ‖p.up f‖ ≤ ‖f‖ :=
  p.extension.norm _ f.val

theorem Bridge.on (p : Bridge i) (f : Exact (bd E 2)) (w) :
    (p.up f).val (induced i 3 w) = f.val w := p.restrict _ f.val w

theorem induced_after (i : E →* K) (j : K →* L) {n : ℕ} (x : C E n) :
    induced (j.comp i) n x = induced j n (induced i n x) := by
  have he : induced (j.comp i) n = (induced j n).comp (induced i n) := by
    apply gen_ext
    intro t;rw [ContinuousLinearMap.comp_apply,induced_gen,induced_gen,induced_gen];rfl
  exact DFunLike.congr_fun he x

theorem on_pull (i : E →* K) {n : ℕ} (f : Co K n) (w : C E n) :
    (pull i).act _ f w = f (induced i _ w) := by
  have h : (pull i).act _ f = f.comp (induced i n) := by
    apply gen_ext
    intro t;rw [pull_gen,ContinuousLinearMap.comp_apply,induced_gen]
  exact DFunLike.congr_fun h w

def Bridge.trans {j : K →* L} (p : Bridge i) (q : Bridge j) :
    Bridge (j.comp i) where
  extension := q.extension.after p.extension
  exactness f h := q.exactness _ (p.exactness f h)
  restrict n f w := by
    change q.extension.act n (p.extension.act n f) _ = _
    rw [induced_after,q.restrict,p.restrict]

def Bridge.core {k : E →* L} {j : E →* K} (p : Bridge k) (r : K →* L)
    (hr : r.comp j = k) : Bridge j where
  extension := (pull r).after p.extension
  exactness f h := by
    obtain ⟨B,hB⟩ := p.exactness f h
    refine ⟨B.comp (induced r 2).toLinearMap,fun w => ?_⟩
    change B (induced r 2 (bd K 2 w)) = (pull r).act 3 (p.extension.act _ f) w
    rw [induced_bd,hB,on_pull]
  restrict n f w := by
    change (pull r).act n (p.extension.act n f) _ = _
    rw [on_pull,← induced_after,hr,p.restrict]

def Bridge.of_charts (p : Charts i 5) : Bridge i where
  extension := p.liftMap
  exactness x h := by
    obtain ⟨u,hu⟩ := h
    refine ⟨p.liftAlg u,fun t => ?_⟩
    have he : u.comp (bd _ 2).toLinearMap = x.toLinearMap := by ext; apply hu
    rw [← p.liftAlg_bd,he]
    rfl
  restrict _ f w := p.liftAlg_id f.toLinearMap w

def Bridge.of_shear (m : Mean) (D : Type) [Group D] : Bridge (Shear.into D) where
  extension := {
    act n := (Shear.operator m n).mkContinuous 1 (fun f => by rw [one_mul]; exact Shear.operator_bound m f)
    norm _ f := Shear.operator_bound m f
    comm n f := by
      apply gen_ext
      intro t
      change Diagonal.eval (Shear.operator m _ (f.comp (bd _ n))) t =
        Diagonal.eval ((Shear.operator m _ f).comp (bd _ n)) t
      rw [Diagonal.eval_comp,Shear.operator_eval,Shear.operator_eval,Diagonal.eval_comp]
      rw [Shear.inflate,← Shear.average_diff]
      rfl
  }
  exactness _ := Shear.operator_exact m
  restrict _ f w := Shear.operator_restrict m f w

theorem Bridge.retraction (p : Bridge i) (n : ℕ) :
    Function.LeftInverse ((pull i).lift n) (p.extension.lift n) := by
  apply CochainMap.retract
  intro f
  apply ContinuousLinearMap.ext
  intro w
  rw [on_pull,p.restrict]

theorem Bridge.section_three (p : Bridge i) : Diagonal.hasSection i 2 := by
  refine ⟨p.extension.lift 2,p.retraction 2,fun x =>
    le_antisymm (p.extension.contraction _) ?_,?_⟩
  · have hh := (pull i).contraction (p.extension.lift 2 x)
    rwa [p.retraction 2 x] at hh
  · rintro x ⟨v,rfl,hv⟩
    exact ⟨_,rfl,p.exactness _ hv⟩

def models (L : Type) [Group L] : Subgroup (Wreath L) where
  carrier := {x | ∃ X, Shadow 5 x X}
  one_mem' := ⟨fun _ => 1,fun _ => rfl,fun _ _ _ _ => rfl,fun _ => Filter.Eventually.of_forall fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨X,hX⟩ ⟨Y,hY⟩
    exact ⟨_,hX.mul hY⟩
  inv_mem' := by
    rintro a ⟨X,hX⟩
    exact ⟨_,hX.inv⟩

def constant (L : Type) [Group L] : L →* models L :=
  (diagonal L).codRestrict _ (fun x => ⟨fun _ => diagonal L x,fun _ => rfl,fun _ _ _ _ => rfl,
    fun _ => Filter.Eventually.of_forall fun _ _ => rfl⟩)

theorem model_charts (L : Type) [Group L] : Nonempty (Charts (constant L) 5) :=
  charts_of_shadow (by decide) (models L).subtype (fun _ => rfl) (fun x => x.property)

end
end ZeroSeminorm.Obstruction
