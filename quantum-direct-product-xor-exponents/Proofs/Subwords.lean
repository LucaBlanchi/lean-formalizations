module

public import Proofs.Mixture
import Mathlib.Tactic.Linarith

/-! Running an arbitrary transition on selected letters of a word. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F p : Vec X} {q t n m : ℕ}
  {f g : Word X n → ℝ}

theorem Transition.times (h : Transition enc n t f) (k : Transition enc n q g) :
    Transition enc n (t+q) (fun w => f w * g w) := by
  obtain ⟨I,_,u,c,hu,hc,e⟩ := h
  obtain ⟨J,_,v,d,hv,hd,r⟩ := k
  refine ⟨I × J,inferInstance,_,tensor c d,pure_product hu hv,?_,?_⟩
  · rw [dot_product,hc,hd,one_mul]
  intro x
  dsimp only
  rw [e,r,dot_product]

theorem Transition.pull (h : Transition enc n t f) (a : Fin n → Fin m) :
    Transition enc m t (fun w => f (w ∘ a)) := by
  obtain ⟨I,_,u,c,hu,hc,e⟩ := h
  exact ⟨I,inferInstance,_,c,hu.lift (fun j => (a j.1,j.2)),hc,fun w => e (w ∘ a)⟩

theorem Transition.letters (h : Transition enc 1 t (fun w => p (w 0))) (s : Finset (Fin n)) :
    Transition enc n (t*s.card) (fun w => ∏ i ∈ s,p (w i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,mul_zero,prod_empty]
    have he : dot (1:Vec Unit) 1 = 1 := by simp [dot]
    exact ⟨Unit,inferInstance,_,1,.start _ he,he,fun _ => he.symm⟩
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,Nat.mul_succ,prod_insert hi]
    rw [add_comm]
    exact (h.pull (fun _ => i)).times ih

def select (s : Finset (Fin n)) (w : Word X n) : Word X s.card :=
  w ∘ (Subtype.val ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm)

theorem Transition.select (s : Finset (Fin n)) {h : Word X s.card → ℝ}
    (hh : Transition enc s.card q h) : Transition enc n q (fun w => h (DirectProduct.select s w)) :=
  hh.pull _

theorem selected_prod (s : Finset (Fin n)) (w : Word X n) (F : Vec X) :
    (∏ i,F (select s w i)) = ∏ i ∈ s,F (w i) := by
  rw [← prod_coe_sort s (fun i => F (w i))]
  exact Equiv.prod_comp (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm (fun i => F (w i.val))

theorem selected_sum (s : Finset (Fin n)) (w : Word X n) (F : Vec X) :
    (∑ i,F (select s w i)) = ∑ i ∈ s,F (w i) := by
  rw [← sum_coe_sort s (fun i => F (w i))]
  exact Equiv.sum_comp (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm (fun i => F (w i.val))

theorem signs_split (s : Finset (Fin n)) (w : Word X n) (F p : Vec X)
    (h : Word X (sᶜ).card → ℝ) :
    (∏ i,F (w i)) * ((∏ i ∈ s,p (w i)) * h (select sᶜ w)) =
      (∏ i ∈ s,F (w i)*p (w i)) * ((∏ i,F (select sᶜ w i)) * h (select sᶜ w)) := by
  rw [selected_prod,prod_mul_distrib,← prod_mul_prod_compl s (fun i => F (w i))]
  ring

end DirectProduct
