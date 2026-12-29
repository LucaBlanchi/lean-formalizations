module

public import Proofs.Blocks

@[expose] public noncomputable section

namespace PadicBetti.Covers.Expr

open Classical

variable {X Y T U V W K I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def rename (r : X → Y) (s : T → U) : Expr X T → Expr Y U
  | .atom x => .atom (r x)
  | .zero => .zero
  | .sub a b => .sub (rename r s a) (rename r s b)
  | .shift t a => .shift (s t) (rename r s a)

theorem eval_rename (A : U → Module.End K V) (r : X → Y) (s : T → U)
    (f : Y → V) (e : Expr X T) :
    eval A f (rename r s e) = eval (A ∘ s) (f ∘ r) e := by
  induction e <;> simp_all [eval,rename]

theorem eval_equiv (A : T → Module.End K V) (B : T → Module.End K W)
    (E : V ≃ₗ[K] W) (h : ∀ t x, E (A t x) = B t (E x)) (x : X → V) (e : Expr X T) :
    E (eval A x e) = eval B (E ∘ x) e := by
  induction e <;> simp_all [eval]

theorem rank_equiv (A : T → Module.End K V) (B : T → Module.End K W)
    (E : V ≃ₗ[K] W) (h : ∀ t x, E (A t x) = B t (E x)) (S : Set (Expr X T)) :
    Module.finrank K (sol S A) = Module.finrank K (sol S B) := by
  let J : (X → V) ≃ₗ[K] (X → W) :=
    { toFun := fun f => E ∘ f
      invFun := fun g => E.symm ∘ g
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp }
  apply rank_eq J
  intro f
  change (∀ e ∈ S, eval A f e = 0) ↔ (∀ e ∈ S, eval B (E ∘ f) e = 0)
  simp only [← eval_equiv A B E h,EmbeddingLike.map_eq_zero_iff]

variable {X' : I → Type} (R : (i : I) → Set (Expr (X' i) T))
    (A : T → Module.End K V)

def stack : Set (Expr (Σ i, X' i) T) := ⋃ i, rename (Sigma.mk i) id '' R i

theorem finite_stack [Finite I] (h : ∀ i, (R i).Finite) : (stack R).Finite :=
  Set.finite_iUnion fun i => (h i).image _

theorem stack_iff (f : (Σ i, X' i) → V) :
    f ∈ sol (stack R) A ↔ ∀ i, (f ∘ Sigma.mk i) ∈ sol (R i) A := by
  change (∀ e ∈ stack R, eval A f e = 0) ↔ _
  simp only [stack,Set.forall_mem_iUnion,Set.forall_mem_image,eval_rename,Function.comp_id]
  rfl

def splitStack : sol (stack R) A ≃ₗ[K] ((i : I) → sol (R i) A) where
  toFun f i := ⟨_,(stack_iff R A f.val).mp f.property i⟩
  invFun x := ⟨(fun i => (x i.1).val i.2),(stack_iff R A _).mpr (fun i => (x i).property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem stack_rank [Fintype I] [∀ i, Fintype (X' i)] [Module.Finite K V] :
    Module.finrank K (sol (stack R) A) = ∑ i, Module.finrank K (sol (R i) A) := by
  rw [(splitStack R A).finrank_eq,Module.finrank_pi_fintype]

end PadicBetti.Covers.Expr
