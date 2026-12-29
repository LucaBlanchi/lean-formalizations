module

public import Proofs.Bank

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {X Y T K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Expr

def subIn (u : X → Expr Y T) : Expr X T → Expr Y T
  | .atom x => u x
  | .zero => .zero
  | .sub a b => .sub (subIn u a) (subIn u b)
  | .shift t a => .shift t (subIn u a)

lemma subIn_spec (u : X → Expr Y T) (A : T → Module.End K V) (f : Y → V) (e : Expr X T) :
    eval A f (subIn u e) = eval A (fun x => eval A f (u x)) e := by
  induction e <;> simp_all [subIn,eval]

end Expr

namespace Letters

variable (L : Letters T) (l : Side → List Step)

abbrev Small (l : Side → List Step) := Unit ⊕ Ports l

/-- Eliminate the primary variable using the cutoff equation before taking
commutators. This preserves nullity and makes every row augmentation zero. -/
def replace : Inputs l → Expr (Small l) T
  | .inl _ => diff L.cutoff (.atom (.inl ()))
  | .inr i => .atom i

def cleared := Expr.subIn (replace L l) '' rows L l

variable (A : T → Module.End K V)

def back (f : Small l → V) : Inputs l → V :=
  fun i => Expr.eval A f (replace L l i)

lemma back_mem (f : Small l → V) :
    f ∈ Expr.sol (cleared L l) A ↔ back L l A f ∈ Expr.sol (rows L l) A := by
  change (∀ e ∈ cleared L l, Expr.eval A f e = 0) ↔ _
  rw [cleared,Set.forall_mem_image]
  simp only [Expr.subIn_spec]
  rfl

lemma exact_back (x : Expr.sol (rows L l) A) :
    back L l A (x.val ∘ Sum.inr) = x.val := by
  have hc := x.property ((diff L.cutoff (aux l)).sub (input l)) (by simp [rows])
  rw [Expr.eval,sub_eq_zero] at hc
  funext i
  cases i with
  | inl a => exact hc
  | inr i => rfl

def clearEquiv : Expr.sol (rows L l) A ≃ₗ[K] Expr.sol (cleared L l) A where
  toFun x := ⟨x.val ∘ Sum.inr, (back_mem L l A _).mpr (by rw [exact_back]; exact x.property)⟩
  invFun x := ⟨_,(back_mem L l A _).mp x.property⟩
  left_inv x := Subtype.ext (exact_back _ _ _ x)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


lemma flat_execute (f : X → K) (s : List Step) (x : Expr X T) (u : Fin s.length → Expr X T)
    (hx : Expr.eval (fun _ => (1:Module.End K K)) f x = 0) :
    (∀ e ∈ (execute L s x u).1, Expr.eval (fun _ => (1:Module.End K K)) f e = 0) ∧
      Expr.eval (fun _ => (1:Module.End K K)) f (execute L s x u).2 = 0 := by
  induction s generalizing x with
  | nil => simp [execute,hx]
  | cons a s ih =>
    have hh := ih (feed L a x (u 0)) (fun i => u i.succ)
      (by cases a <;> simp [feed,diff,Expr.eval,hx])
    simp only [execute,Set.forall_mem_insert]
    exact ⟨⟨by cases a <;> simp [rule,diff,Expr.eval],hh.1⟩,hh.2⟩

lemma zero_augmentation (f : Small l → K) :
    f ∈ Expr.sol (cleared L l) (fun _ => (1:Module.End K K)) := by
  let A := fun _ : T => (1:Module.End K K)
  rw [back_mem]
  let g := back L l A f
  have h : Expr.eval A g (input l) = 0 := by simp [A,input,g,back,replace,diff,Expr.eval]
  have H (s : Side) :
      (∀ e ∈ (circuit L l s).1, Expr.eval A g e = 0) ∧ Expr.eval A g (circuit L l s).2 = 0 :=
    flat_execute L g _ _ _ h
  change ∀ e ∈ rows L l, Expr.eval A g e = 0
  simp only [rows,Set.forall_mem_insert,Set.forall_mem_iUnion,Set.forall_mem_union]
  refine ⟨by simp [A,diff,Expr.eval],?_,fun t => ⟨?_,(H _).1,(H _).1⟩⟩
  · rw [Expr.eval,h]; simp [A,diff,Expr.eval]
  · rw [Expr.eval,(H _).2,(H _).2,sub_zero]

end Letters
end PadicBetti.Covers
