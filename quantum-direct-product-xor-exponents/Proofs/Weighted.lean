module

public import Proofs.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Self-adjoint operators with prescribed eigenvectors. They vanish on the orthogonal complement. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X : Type} [Fintype X]


def CoherentFamily (R : Vec X → ℝ → Prop) :=
  ∀ x a y b, R x a → R y b → a=b ∨ dot x y = 0

def visible (R : Vec X → ℝ → Prop) := Submodule.span ℝ {x | ∃ a,R x a}

def Graph (R : Vec X → ℝ → Prop) :=
  Submodule.span ℝ {x : Vec X × Vec X | ∃ a, R x.1 a ∧ x.2 = a • x.1}

variable {R : Vec X → ℝ → Prop}

omit [Fintype X] in
theorem extend_graph {x : Vec X} (h : x ∈ visible R) :
    ∃ y : Vec X, (x,y) ∈ Graph R := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨a • x,Submodule.subset_span ⟨a,ha,rfl⟩⟩
  | zero => exact ⟨0,(Graph R).zero_mem⟩
  | add x y _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨a+b,(Graph R).add_mem ha hb⟩
  | smul a x _ u =>
    obtain ⟨b,hb⟩ := u
    exact ⟨a • b,(Graph R).smul_mem _ hb⟩

omit [Fintype X] in
theorem output_mem {p : Vec X × Vec X} (hp : p ∈ Graph R) : p.2 ∈ visible R := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,e⟩ := hx
    rw [e]
    exact (visible R).smul_mem _ (Submodule.subset_span ⟨_,ha⟩)
  | zero => exact (visible R).zero_mem
  | add _ _ _ _ u v => exact (visible R).add_mem u v
  | smul _ _ _ u => exact (visible R).smul_mem _ u

theorem graph_relation (h : CoherentFamily R) {p : Vec X × Vec X} (hp : p ∈ Graph R)
    {w : Vec X} {c : ℝ} (hw : R w c) : dot p.2 w = c * dot p.1 w := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,e⟩ := hx
    rw [e,dot_scale]
    rcases h _ _ _ _ ha hw with rfl|e
    · rfl
    simp [e]
  | zero => simp
  | add _ _ _ _ u v => simp only [Prod.snd_add,Prod.fst_add,addition,u,v,mul_add]
  | smul _ _ _ u => simp only [Prod.smul_snd,Prod.smul_fst,dot_scale,u];ring

theorem visible_unique {x y : Vec X} (hx : x ∈ visible R) (hy : y ∈ visible R)
    (h : ∀ w c, R w c → dot x w = dot y w) : x=y := by
  by_contra hn
  apply dot_ne (sub_ne_zero.mpr hn)
  have he (v) (hv : v ∈ visible R) : dot (x-y) v = 0 := by
    induction hv using Submodule.span_induction with
    | mem w hw => obtain ⟨c,hc⟩ := hw;rw [dot_sub,h w c hc,sub_self]
    | zero => simp
    | add _ _ _ _ u v => rw [add_right,u,v,add_zero]
    | smul _ _ _ u => rw [scale_right,u,mul_zero]
  exact he _ ((visible R).sub_mem hx hy)

theorem weighted (h : CoherentFamily R) :
    ∃ B : End X, self B ∧ (∀ x, B x ∈ visible R) ∧ ∀ x c,R x c → B x = c • x := by
  have f (x : Vec X) : ∃ y ∈ visible R, ∀ w c,R w c → dot y w = c * dot x w := by
    obtain ⟨p,hp,e⟩ := project (visible R) x
    obtain ⟨z,hz⟩ := extend_graph hp
    exact ⟨z,output_mem hz,fun w c hw => (graph_relation h hz hw).trans
      (congrArg (c * ·) (e w (Submodule.subset_span ⟨_,hw⟩)))⟩
  choose F hf he using f
  let B : End X :=
    { toFun := F
      map_add' x y := by
        refine visible_unique (hf _) ((visible R).add_mem (hf _) (hf _)) ?_
        intro w c hw
        rw [addition (F _),he _ w c hw,he _ w c hw,he _ w c hw,addition,mul_add]
      map_smul' c x := by
        rw [RingHom.id_apply]
        refine visible_unique (hf _) ((visible R).smul_mem _ (hf _)) ?_
        intro w t hw
        rw [dot_scale,he _ w t hw,he _ w t hw,dot_scale];ring }
  have eig (x c) (hx : R x c) : B x = c • x := by
    refine visible_unique (hf _) ((visible R).smul_mem _ (Submodule.subset_span ⟨_,hx⟩)) ?_
    intro w t hw
    change dot (F x) w = _
    rw [dot_scale,he _ w t hw]
    rcases h _ _ _ _ hx hw with rfl|e
    · rfl
    simp [e]
  have hw (x y) (hy : y ∈ visible R) : dot (B x) y = dot x (B y) := by
    induction hy using Submodule.span_induction with
    | mem w h => obtain ⟨c,hc⟩ := h;rw [eig _ _ hc,scale_right];exact he _ w c hc
    | zero => simp
    | add _ _ _ _ u v => rw [map_add,add_right,add_right,u,v]
    | smul _ _ _ u => rw [map_smul,scale_right,scale_right,u]
  refine ⟨B,?_,hf,eig⟩
  intro x y
  obtain ⟨p,hp,e⟩ := project (visible R) y
  have hy : B p = B y := by
    refine visible_unique (hf _) (hf _) ?_
    intro w c h
    change dot (F p) w = dot (F y) w
    rw [he _ w c h,he _ w c h,e _ (Submodule.subset_span ⟨_,h⟩)]
  rw [dot_comm,←e (B x) (hf x),dot_comm,hw x p hp,hy]

end DirectProduct.Layers
