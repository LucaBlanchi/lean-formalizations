module

public import Proofs.ClockJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Completing first derivatives to an orthogonal device. A separate set
of memory coordinates supplies every missing off-diagonal entry. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A W : Type} [Fintype W] [Fintype X] {enc : X → Cube A} {F : Vec X} {d : ℝ}

omit [Fintype X] in
theorem separators (hi : Function.Injective enc) :
    ∃ j : X × X → Option A,∀ x y,x ≠ y →
      phase (enc x) (j (x,y)) * phase (enc y) (j (x,y)) = -1 := by
  have h (p : X × X) : ∃ i : Option A,p.1 ≠ p.2 →
      phase (enc p.1) i * phase (enc p.2) i = -1 := by
    by_cases h : p.1 = p.2
    · exact ⟨none,fun he => False.elim (he h)⟩
    obtain ⟨i,he⟩ := Function.ne_iff.mp (hi.ne h)
    refine ⟨some i,fun _ => ?_⟩
    unfold phase
    cases ex : enc p.1 i <;> cases ey : enc p.2 i <;> simp_all
  choose j hj using h
  exact ⟨j,fun x y => hj (x,y)⟩

def defect (enc : X → Cube A) (j : W → Option A) (u v : X → Vec W) (x y : X) :=
  dot (u x) (v y) - dot (phaseMem j (enc x) (u x)) (phaseMem j (enc y) (v y))

omit [Fintype W] [Fintype X] in
@[simp] theorem phase_zero (j : W → Option A) (x : Cube A) : phaseMem j x 0 = 0 := by
  ext i;simp [phaseMem]

omit [Fintype X] in
theorem defect_symm (j : W → Option A) (u v : X → Vec W) (x y : X) :
    defect enc j u v x y = defect enc j v u y x := by
  rw [defect,defect,dot_comm (u x),dot_comm (phaseMem _ _ (u x))]

omit [Fintype X] in
theorem defect_sum {I : Type} [Fintype I] (j : W → Option A) (k : I → Option A)
    (u v : X → Vec W) (a b : X → Vec I) (x y : X) :
    defect enc (Sum.elim j k) (fun x => Sum.elim (u x) (a x))
      (fun x => Sum.elim (v x) (b x)) x y =
      defect enc j u v x y + defect enc k a b x y := by
  simp only [defect,dot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,phaseMem]
  ring

omit [Fintype X] in
theorem defect_expand (j : W → Option A) (u v : X → Vec W) (x y : X) :
    defect enc j u v x y = ∑ i,(1-phase (enc x) (j i)*phase (enc y) (j i))*u x i*v y i := by
  unfold defect dot
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold phaseMem;ring

theorem realize_defect (hi : Function.Injective enc) (K : Kernel X)
    (hs : ∀ x y,K x y = K y x) (hd : ∀ x,K x x = 0) :
    ∃ (j : X × X → Option A) (u : X → Vec (X × X)),∀ x y,defect enc j u u x y = K x y := by
  obtain ⟨j,hj⟩ := separators hi
  let u := fun x (p : X × X) => (if p.1=x then (1:ℝ) else 0) + if p.2=x then K p.1 p.2/4 else 0
  refine ⟨j,u,fun x y => ?_⟩
  by_cases h : x=y
  · subst y;rw [defect,phaseMem_dot,sub_self,hd]
  rw [defect_expand]
  let a := fun p : X × X => (1-phase (enc x) (j p)*phase (enc y) (j p))*u x p*u y p
  have e : (∑ p,a p) = ∑ p ∈ ({(x,y),(y,x)}:Finset (X × X)),a p := by
    symm
    refine sum_subset (subset_univ _) ?_
    rintro ⟨i,k⟩ _ hn
    simp [Prod.mk.injEq] at hn
    simp only [a,u]
    split_ifs <;> simp_all
  rw [e,sum_insert (by simp [h]),sum_singleton]
  have hj' : phase (enc x) (j (y,x))*phase (enc y) (j (y,x)) = -1 := by
    rw [mul_comm,hj y x (Ne.symm h)]
  simp [a,u,h,Ne.symm h,hj x y h,hj',hs y x]
  ring

structure Tangent (enc : X → Cube A) (F : Vec X) (d : ℝ) extends Catalyst enc F d where
  r : X → Vec Mem
  mixed : ∀ x y,defect enc j v r x y = d * F x * F y - dot (v x) (v y)
  diagonal : ∀ x,2*dot (v x) (r x) = -(d+d^2)

theorem Tangent.complete (T : Tangent enc F d) (hi : Function.Injective enc)
    (hf : ∀ x,F x*F x=1) :
    ∃ (j : T.Mem ⊕ X × X → Option A) (v r : X → Vec (T.Mem ⊕ X × X)),
      (∀ x,dot (v x) (v x) = d) ∧
      (∀ x y,defect enc j v v x y = 1 - F x*F y) ∧
      (∀ x y,defect enc j v r x y = d*F x*F y - dot (v x) (v y)) ∧
      (∀ x y,defect enc j r r x y = -(d^2 * F x*F y) -
        dot (v x) (v y) - dot (v x) (r y) - dot (r x) (v y)) := by
  let K : Kernel X := fun x y => -(d^2 * F x*F y) - dot (T.v x) (T.v y) -
    dot (T.v x) (T.r y) - dot (T.r x) (T.v y) - defect enc T.j T.r T.r x y
  have hs (x y) : K x y = K y x := by
    unfold K
    rw [defect_symm,dot_comm (T.v x),dot_comm (T.v x),dot_comm (T.r x)]
    ring
  have hd (x) : K x x = 0 := by
    unfold K
    rw [defect,phaseMem_dot,dot_comm (T.r x) (T.v x),T.cost, mul_assoc,hf]
    linarith [T.diagonal x]
  obtain ⟨j,w,hw⟩ := realize_defect hi K hs hd
  refine ⟨Sum.elim T.j j,fun x => Sum.elim (T.v x) 0,fun x => Sum.elim (T.r x) (w x),?_,?_,?_,?_⟩
  · intro x;rw [dot_join,T.cost,dot_zero,add_zero]
  · intro x y
    rw [defect_sum]
    simp [defect]
    simpa using sub_eq_iff_eq_add.mpr
      (show dot (T.v x) (T.v y) = 1 - F x*F y +
        dot (phaseMem T.j (enc x) (T.v x)) (phaseMem T.j (enc y) (T.v y)) by linarith [T.equation x y])
  · intro x y
    rw [defect_sum,T.mixed,dot_join]
    simp [defect]
  · intro x y
    rw [defect_sum,hw,dot_join,dot_join,dot_join]
    simp [K]

end DirectProduct.Clock
