module

public import Proofs.Gates

/-! Discarded probability is held in an idle orthogonal register. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {W I X Y A : Type} [Fintype W] [Fintype I] [Fintype X] {t : ℕ}
    {enc : X → Cube A} {u : X → Vec W}

def Reach (enc : X → Cube A) (t : ℕ) (u : X → Vec W) :=
  ∃ (D : Type) (_ : Fintype D) (v : Cube A → Vec D), Pure A D t v ∧
  ∃ (N : Type) (_ : Fintype N) (d : X → Vec N),
    ∀ x y, dot (v (enc x)) (v (enc y)) = dot (u x) (u y) + dot (d x) (d y)

omit [Fintype X] in
theorem Reach.start (enc : X → Cube A) (w : Vec W) (hw : dot w w = 1) :
    Reach enc 0 (fun _ => w) :=
  ⟨W, inferInstance,_,Pure.start w hw,Empty,inferInstance,fun _ => Empty.elim,
    by simp [dot]⟩

omit [Fintype X] in
theorem Reach.project (h : Reach enc t u) {D : Type} [Fintype D]
    (v : X → Vec I) (d : X → Vec D)
    (e : ∀ x y, dot (u x) (u y) = dot (v x) (v y) + dot (d x) (d y)) :
    Reach enc t v := by
  obtain ⟨J,_,a,ha,N,_,b,hb⟩ := h
  refine ⟨J,inferInstance,a,ha,D ⊕ N,inferInstance,fun x => Sum.elim (d x) (b x),?_⟩
  intro x y
  rw [hb,e,dot_join,add_assoc]

omit [Fintype X] in
theorem Reach.rotate (h : Reach enc t u) (v : X → Vec I)
    (e : ∀ x y, dot (u x) (u y) = dot (v x) (v y)) :
    Reach enc t v := by
  exact h.project v (fun _ => (0 : Vec Empty)) (by simp [e,show dot (0 : Vec Empty) 0 = 0 by simp [dot]])

theorem Reach.realize (h : Reach enc t u) :
    ∃ (D : Type) (_ : Fintype D) (v : Cube A → Vec (D ⊕ W)), Pure A (D ⊕ W) t v ∧
      ∀ x i, v (enc x) (Sum.inr i) = u x i := by
  obtain ⟨J,_,a,ha,N,_,b,hb⟩ := h
  let c (x : X) := Sum.elim (0 : Vec J) (Sum.elim (b x) (u x))
  let d (x : X) := Sum.elim (a (enc x)) (0 : Vec (N ⊕ W))
  obtain ⟨G,hG⟩ := align d c (by
    ext x y
    change dot (d x) (d y) = dot (c x) (c y)
    rw [show dot (d x) (d y) = _ from dot_join _ _ _ _,show dot (c x) (c y) = _ from dot_join _ _ _ _,
      dot_join,hb,add_comm (dot (u x) _)]
    simp [dot])
  let D := J ⊕ N
  let e : (J ⊕ (N ⊕ W)) ≃ (D ⊕ W) := (Equiv.sumAssoc J N W).symm
  let a' := fun x => Sum.elim (a x) (0 : Vec (N ⊕ W))
  have lift {q : ℕ} {s : Cube A → Vec (J ⊕ (N ⊕ W))} (hs : Pure A _ q s) :
      Pure A (D ⊕ W) q (fun x i => s x (e.symm i)) := by
    have dote (r l : Vec (J ⊕ (N ⊕ W))) :
        dot (fun i => r (e.symm i)) (fun i => l (e.symm i)) = dot r l :=
      e.symm.sum_comp (fun j => r j*l j)
    induction hs with
    | start r hr => exact .start _ (by rw [dote,hr])
    | free _ F ih =>
      let G' : Gate (D ⊕ W) := {
        act := { toFun := fun v i => F.act (fun j => v (e j)) (e.symm i)
                 map_add' := by
                   intro v w
                   rw [show (fun j => (v+w) (e j)) = (fun j => v (e j)) + (fun j => w (e j)) from rfl,map_add];rfl
                 map_smul' := by
                   intro k v
                   rw [show (fun j => (k • v) (e j)) = k • (fun j => v (e j)) from rfl,map_smul];rfl }
        preserve := by
          intro v w
          simp only [LinearMap.coe_mk,AddHom.coe_mk,dote,F.preserve]
          exact e.sum_comp (fun j => v j * w j) }
      convert ih.free G' using 1
      ext;simp [G']
    | query _ p ih => exact ih.query (p ∘ e.symm)
  refine ⟨D,inferInstance,_,lift ((ha.expand (N ⊕ W)).free G),?_⟩
  intro x i
  exact congrFun (hG x) (.inr (.inr i))

theorem Reach.query (h : Reach enc t u) (j : W → A) :
    Reach enc (t+1) (fun x => flipMem j (enc x) (u x)) := by
  obtain ⟨D,_,v,hv,he⟩ := h.realize
  let a : D ⊕ W → Option A := Sum.elim (fun _ => none) (fun i => some (j i))
  refine ⟨_,inferInstance,_,hv.query a,D,inferInstance,fun x k => v (enc x) (.inl k),?_⟩
  intro x y
  simp only [dot,Fintype.sum_sum_type,a,Sum.elim_inl,Sum.elim_inr,he,flipMem]
  rw [add_comm]
  simp [phase]

theorem Reach.search [Nonempty Y] {n : ℕ} {u : Word X n → Vec W} (h : Reach (codes enc n) t u)
    (R : X → Y → Prop) (o : W → Word Y n) :
    ∃ f,Search enc R n t f ∧ ∀ x,marks (rights R n) x o (u x) ≤ f x := by
  obtain ⟨D,_,v,hv,he⟩ := h.realize
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  refine ⟨_,.pure _ t le_rfl _ hv (Sum.elim (fun _ _ => y) o),?_⟩
  intro x
  unfold success
  rw [Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by split <;>simp [sq_nonneg]) ?_
  refine sum_le_sum fun i _ => ?_
  change (if rights R n x (o i) then (u x i)^2 else 0) ≤ _
  by_cases hh : ∀ k,R (x k) (o i k)
  · have ee : v (input enc x) (Sum.inr i) = u x i := he x i
    simp [rights,hh,ee]
  · simp [rights,hh]

end DirectProduct
