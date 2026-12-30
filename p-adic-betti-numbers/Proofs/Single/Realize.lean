module

public import Proofs.Single.Projection

public import Proofs.Single.Ledger

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
open Double
variable {A Y D P Q : Type} [Group D] [Group P] [Group Q] [Fintype J]

def reduce (π : P →* Q) : D × P →* D × Q := (MonoidHom.id D).prodMap π

omit [Fintype J] in
lemma framed (g : Bool → H) (f : R → H) (t : H →* Q) (a : Frame J R) :
    t (frame g f a) = frame (t ∘ g) (t ∘ f) a := by
  rcases a with x|b|j|a <;> simp [frame]

variable (p : ℕ) (e : FreeGroup Bool →* P) (π : P →* Q)
    (σ : A → D × Q) (w : Expr Y A)

def fitting (θ : GroupOf J w.word →* D × P) : Prop :=
  Function.Injective θ ∧
  (∀ a, reduce π (signs w.word θ (.inl a)) =
    frame (fun b => (1,π (e (of b)))) (pad σ) a) ∧
  (∀ a, reduce π (signs w.word θ (.inr a)) =
    frame (fun b => (1,π (e (of b)))) (pad σ) a) ∧
  covered p e π ((MonoidHom.snd D P).comp (θ.comp (row (tail J w.word) true)))

variable [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
    [Fintype A] [Fintype Y] [Finite Q] [hp : Fact p.Prime]

lemma realize (he : Function.Injective e) (hπ : IsClosed (π.ker : Set P))
    (hs : Function.Surjective (π.comp e)) (s : Finset (FreeGroup Bool))
    (h : Subgroup.closure (s : Set _) = (π.comp e).ker) :
    ∃ θ : GroupOf (↥s) w.word →* D × P, fitting p e π σ w θ := by
  let d : Frame (↥s) (Y ⊕ A) → D := frame (fun _ => 1) (pad (Prod.fst ∘ σ))
  let t := FreeGroup.lift d
  let f := pad (Y:=Y) (Prod.snd ∘ σ)
  obtain ⟨χ,hχ,hm,hu⟩ := create π e p he hs s h f
  have hh : π (χ (Double.edge (tail (↥s) w.word))) = 1 :=
    flat _ (fun b => π (e (of b))) w (π.comp χ) hm
  have : Countable (FreeGroup (Letters (↥s) (Y ⊕ A))) := FreeGroup.toWord_injective.countable
  have : Countable (Source (tail (↥s) w.word)) := (PresentedGroup.mk_surjective _).countable
  obtain ⟨z,hz,h₁,h₂⟩ := Double.faithful _ χ hχ π hπ hh
  let u := glue (tail (↥s) w.word) t t rfl
  let θ := u.prod z
  have ht (a : Frame (↥s) (Y ⊕ A)) (b : Bool) :
      u (row (tail (↥s) w.word) b (of a)) = d a := by
    have H := DFunLike.congr_fun (glue_row (tail (↥s) w.word) t t rfl b) (of a)
    simpa [MonoidHom.comp_apply,t] using H
  have hu' : (MonoidHom.snd D P).comp (θ.comp (row _ true)) = χ :=
    MonoidHom.ext h₁
  refine ⟨θ,fun _ _ h' => hz (congrArg Prod.snd h'),?_,?_,by rw [hu']; exact hu⟩
  · intro a
    change (u (row _ true (of a)),π (z (row _ true (of a)))) = _
    rw [ht,h₁,hm]
    rcases a with x|b|j|y|a <;> rfl
  · intro a
    change (u (row _ false (of a)),π (z (row _ false (of a)))) = _
    rw [ht,h₂,hm]
    rcases a with x|b|j|y|a <;> rfl

end PadicBetti.Single
