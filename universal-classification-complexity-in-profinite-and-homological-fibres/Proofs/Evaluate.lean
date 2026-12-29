module

public import Proofs.Coordinates

@[expose] public noncomputable section

namespace ProfiniteFibres.Arithmetic

variable {X : Type} [Primcodable X]

abbrev Letters (X : Type) := List (X × Bool)

def Realizes (ρ : FreeGroup X → MulAut Plane) :=
  ∃ f : Letters X → Coordinates → Coordinates, Primrec₂ f ∧
    ∀ w p, read (f w p) = ρ (FreeGroup.mk w) (read p)

lemma Realizes.const (A : MulAut Plane) : Realizes (fun _ : FreeGroup X => A) :=
  ⟨fun _ => action A,(prim_action A).comp Primrec.snd,fun _ => read_action A⟩

lemma Realizes.prod {ρ σ : FreeGroup X → MulAut Plane} (h : Realizes ρ) (g : Realizes σ) :
    Realizes (fun w => ρ w * σ w) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨l,hl,he'⟩ := g
  exact ⟨fun w p => f w (l w p),hf.comp Primrec.fst hl,fun w p => by simp [he,he']⟩

variable (E : FreeGroup X →* MulAut Plane)

def atom (i : X × Bool) := E (FreeGroup.mk [i])

omit [Primcodable X] in
lemma letter (i : X × Bool) (w : Letters X) : E (FreeGroup.mk (i::w)) =
    atom E i * E (FreeGroup.mk w) := (map_mul E (FreeGroup.mk [i]) (FreeGroup.mk w))

variable [Finite X]

lemma forward : Realizes E := by
  let f (i : X × Bool) (c : Coordinates) := action (atom E i) c
  have hf : Primrec₂ f := lookup f (fun i => prim_action _)
  let F (w : Letters X) (p : Coordinates) := w.foldr f p
  have hF : Primrec₂ F := Primrec.list_foldr Primrec.fst Primrec.snd
    (h:=fun _ p => f p.1 p.2) (hf.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  refine ⟨F,hF,?_⟩
  intro w p
  induction w with
  | nil => simp [F,show FreeGroup.mk ([] : Letters X) = 1 from rfl]
  | cons i w ih =>
    change read (action _ (F w p)) = _
    rw [read_action,ih,letter,MulAut.mul_apply]

lemma backward : Realizes (fun w => (E w)⁻¹) := by
  let f (c : Coordinates) (i : X × Bool) := action (atom E i)⁻¹ c
  have hf : Primrec₂ (fun i c => f c i) := lookup _ (fun i => prim_action _)
  let F (w : Letters X) (p : Coordinates) := w.foldl f p
  have hF : Primrec₂ F := Primrec.list_foldl Primrec.fst Primrec.snd
    (h:=fun _ p => f p.1 p.2) (hf.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd))
  refine ⟨F,hF,?_⟩
  intro w p
  induction w generalizing p with
  | nil => simp [F,show FreeGroup.mk ([] : Letters X) = 1 from rfl]
  | cons i w ih =>
    change read (F w (action _ p)) = _
    simp only [ih,read_action,letter,mul_inv_rev,MulAut.mul_apply]

lemma conjugate (A t : MulAut Plane) :
    Realizes (fun w => MulAut.conj (E w * t) A) := by
  simp only [MulAut.conj_apply,mul_inv_rev]
  exact (((forward E).prod (.const t)).prod (.const A)).prod ((Realizes.const t⁻¹).prod (backward E))

end ProfiniteFibres.Arithmetic
