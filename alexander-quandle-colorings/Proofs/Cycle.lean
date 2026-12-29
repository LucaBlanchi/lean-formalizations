module
public import Proofs.Defs
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

open Function
variable {K : Type} [Fintype K] [DecidableEq I] [DecidableEq K]

def delta (i j : I) : ℤ := if j = i then 1 else 0
theorem delta_dot (i : I) (x : I → A) : dot (delta i) x = x i := by
  simp [dot, delta, ite_smul]

abbrev Aux (I K : Type) (n : ℕ) := I ⊕ K × Fin (n+1)
def program (n : ℕ) (u : I → I) (L : K → I → ℤ) :
    Matrix (Aux I K n) (Aux I K n) ℤ :=
  fun i => match i with
  | .inl a => delta (.inl (u a))
  | .inr (k,j) => if h : j.val < n then delta (.inr (k,⟨j.val+1,by omega⟩))
    else fun b => delta (.inr (k,0)) b + Sum.elim (L k) (fun _ => 0) b

def solves (r : A →+ A) (u : I → I) (L : K → I → ℤ) (x : I → A) :=
  (∀ i, r (x i) = x (u i)) ∧ ∀ k, dot (L k) x = 0

variable (r : A →+ A) (n : ℕ) (u : I → I) (L : K → I → ℤ)

theorem tail_dot (x : Aux I K n → A) (k : K) :
    dot (program n u L (.inr (k, Fin.last n))) x =
    x (.inr (k,0)) + dot (L k) (x ∘ Sum.inl) := by
  simp only [program,  Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  unfold dot
  simp only [add_smul, sum_add_distrib]
  rw [show ∑ i, delta (Sum.inr (k,(0 : Fin (n+1)))) i • x i = _ from delta_dot _ x]
  simp [Fintype.sum_sum_type]

theorem cycle_iff (hp : (⇑r)^[n+1] = id) (x : Aux I K n → A) :
    (∀ i, r (x i) = dot (program n u L i) x) ↔
      solves r u L (x ∘ Sum.inl) ∧ ∀ k (j : Fin (n+1)),
        x (.inr (k,j)) = (⇑r)^[j.val] (x (.inr (k,0))) := by
  constructor
  · intro h
    have e (k : K) (j : Fin (n+1)) :
        x (.inr (k,j)) = (⇑r)^[j.val] (x (.inr (k,0))) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have t := h (.inr (k,j.castSucc))
        simp only [program, Fin.val_castSucc,j.isLt,↓reduceDIte,delta_dot] at t
        rw [Fin.val_castSucc] at ih
        rw [Fin.val_succ, iterate_succ_apply', ← ih]
        exact t.symm
    refine ⟨⟨fun i => ?_,fun k => ?_⟩,e⟩
    · simpa [program,delta_dot] using h (.inl i)
    · have t := h (.inr (k,Fin.last n))
      rw [tail_dot,e k (Fin.last n),Fin.val_last,← iterate_succ_apply' (⇑r), hp,id_eq] at t
      exact (add_eq_left.mp t.symm)
  · rintro ⟨⟨h,d⟩,e⟩ (i | ⟨k,j⟩)
    · simpa [program, delta_dot] using h i
    · by_cases hj : j.val < n
      · simp only [program,  hj, ↓reduceDIte, delta_dot]
        rw [e k j,e k ⟨j.val+1,by omega⟩,iterate_succ_apply']
      · have : j = Fin.last n := Fin.ext (by simp; omega)
        subst j
        rw [tail_dot, d,add_zero,e k (Fin.last n),Fin.val_last,← iterate_succ_apply' (⇑r),hp]; rfl

theorem test_program (hp : (⇑r)^[n+1] = id) :
    test r (program n u L) = Nat.card {x // solves r u L x} * Nat.card (K → A) := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun x => (⟨x.val ∘ Sum.inl, ((cycle_iff r n u L hp x.val).mp x.property).1⟩,
      fun k => x.val (.inr (k,0)))
    invFun := fun x => ⟨Sum.elim x.1.val (fun kj => (⇑r)^[kj.2.val] (x.2 kj.1)),
      (cycle_iff r n u L hp _).mpr ⟨x.1.property,fun k j => rfl⟩⟩
    left_inv := fun x => Subtype.ext (funext fun i => by
      rcases i with a|⟨k,j⟩
      · rfl
      · exact (((cycle_iff r n u L hp x.val).mp x.property).2 k j).symm)
    right_inv := fun x => rfl }
end Alexander
