module

public import Proofs.ComplexBatch

/-! Complex polynomial squares and real sums of squares give exactly
the same cone. The proof splits the complex span into real coordinates. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A : Type} {q : ℕ}

def complexLow (A : Type) (d : ℕ) : Submodule ℂ (Cube A → ℂ) :=
  Submodule.span ℂ {u | ∃ n < d, ∃ a : Fin n → A, u = fun x => (character a x:ℂ)}

def complexSquares (p : Vec (Cube A)) (q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (v : Cube A → I → ℂ),
    (∀ i, (fun x => v x i) ∈ complexLow A (q+1)) ∧ ∀ x, realPart (v x) (v x) = p x

theorem complexLow.parts {z : Cube A → ℂ} (h : z ∈ complexLow A q) :
    (fun x => (z x).re) ∈ low A q ∧ (fun x => (z x).im) ∈ low A q := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨(low _ _).zero_mem,(low _ _).zero_mem⟩
  | add v w _ _ a b => exact ⟨(low _ _).add_mem a.1 b.1,(low _ _).add_mem a.2 b.2⟩
  | smul a v _ h =>
    simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
    exact ⟨(low _ _).sub_mem ((low _ _).smul_mem a.re h.1) ((low _ _).smul_mem a.im h.2),
      (low _ _).add_mem ((low _ _).smul_mem a.re h.2) ((low _ _).smul_mem a.im h.1)⟩
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    exact ⟨Submodule.subset_span ⟨n,hn,a,rfl⟩,(low _ _).zero_mem⟩

theorem low_extend {u : Vec (Cube A)} (h : u ∈ low A q) : extendState u ∈ complexLow A q := by
  induction h using Submodule.span_induction with
  | zero =>
    convert (complexLow A q).zero_mem using 1
    funext x;simp [extendState]
  | add v w _ _ a b =>
    convert (complexLow _ _).add_mem a b using 1
    funext x;simp [extendState]
  | smul a v _ h =>
    convert (complexLow _ _).smul_mem (a:ℂ) h using 1
    funext x;simp [extendState]
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    exact Submodule.subset_span ⟨n,hn,a,rfl⟩

theorem squares_eq (p : Vec (Cube A)) (q : ℕ) : complexSquares p q ↔ squares p q := by
  constructor
  · rintro ⟨I,_,v,hv,he⟩
    refine ⟨_,inferInstance,fun x => splitState (v x),?_,fun x => (splitState_inner _ _).trans (he x)⟩
    rintro ⟨b,i⟩
    cases b
    · exact (complexLow.parts (hv i)).2
    exact (complexLow.parts (hv i)).1
  rintro ⟨I,_,v,hv,he⟩
  exact ⟨_,inferInstance,fun x => extendState (v x),fun i => low_extend (hv i),
    fun x => (extend_realPart _ _).trans (he x)⟩

end ParityComposition
