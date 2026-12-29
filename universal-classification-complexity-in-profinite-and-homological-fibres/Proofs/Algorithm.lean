module

public import Proofs.Evaluate

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid Arithmetic

abbrev Code := Coordinates × Coordinates

variable {X Y : Type} [Primcodable X] [Finite X]

def Evaluates (ρ : FreeGroup X → MulAut RankFour) :=
  ∃ f : List (X × Bool) → Code → Code, Primrec₂ f ∧
    ∀ w p, read4 (f w p) = ρ (FreeGroup.mk w) (read4 p)

omit [Finite X] in
lemma blocks {A B : FreeGroup X → MulAut Plane} (ha : Realizes A) (hb : Realizes B) :
    Evaluates (fun w => MulEquiv.prodCongr (A w) (B w)) := by
  obtain ⟨f,hf,he⟩ := ha
  obtain ⟨g,hg,hg'⟩ := hb
  refine ⟨fun w p => (f w p.1,g w p.2),?_,?_⟩
  · exact (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
      (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  · intro w p
    simp [read4,he,hg']; rfl

lemma algorithm {ρ : FreeGroup X → Base Y →* MulAut RankFour} (h : FiniteRecipe ρ) (b : Base Y) :
    Evaluates (fun w => ρ w b) := by
  obtain ⟨A,B,E,t,_,_,_,_,he⟩ := h
  induction b using Coprod.induction_on with
  | inl a =>
    simp only [fun w => (he w a).1]
    exact blocks (.const _) (.const _)
  | inr a =>
    simp only [fun w => (he w a).2]
    exact blocks (.const _) (conjugate E _ _)
  | mul u v ha hb =>
    obtain ⟨f,hf,he⟩ := ha
    obtain ⟨g,hg,hg'⟩ := hb
    exact ⟨fun w p => f w (g w p),hf.comp Primrec.fst hg,fun w p => by simp [he,hg']⟩

lemma all_codes (p : RankFour) : ∃ c : Code, read4 c = p := by
  have he (v : Plane) : read (coords v) = v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [read,coords]
  exact ⟨(coords p.1,coords p.2),by simp [read4,he]⟩

theorem effective {n : ℕ} (S : Set (FreeGroup (Fin n))) [Finite S] :
    ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
      (ρ : FreeGroup (Fin n) → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies (PresentedGroup.mk S) ρ ∧
      ∀ b : Base Y, ∀ p : RankFour, ∃ f : List (Fin n × Bool) → Code,
        Primrec f ∧ ∀ w, read4 (f w) = ρ (FreeGroup.mk w) b p := by
  obtain ⟨Y,hY,m,e,ρ,hr,h⟩ := universal S
  refine ⟨Y,hY,m,e,ρ,hr,h,?_⟩
  intro b p
  obtain ⟨c,rfl⟩ := all_codes p
  obtain ⟨f,hf,he⟩ := algorithm hr b
  exact ⟨fun w => f w c,hf.comp Primrec.id (.const c),fun w => he w c⟩

end ProfiniteFibres
