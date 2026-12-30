module

public import Proofs.Translations
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The code of disjoint parity checks consists of unions of whole blocks. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Blocks
open Finset Code
open scoped Classical symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ}

abbrev Domain (n : I → ℕ) := Σ i,Fin (n i)

def andParity (n : I → ℕ) (x : Cube (Domain n)) :=
  decide (∀ i,parity (Fin (n i)) (fun j => x ⟨i,j⟩) = true)

def cost (n : I → ℕ) := ∑ i,(n i+1)/2

def whole (n : I → ℕ) (T : Finset I) : Finset (Domain n) :=
  T.sigma (fun _ => univ)
def code (n : I → ℕ) := univ.image (whole n)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_whole (T : Finset I) (i : I) (j : Fin (n i)) :
    (⟨i,j⟩ : Domain n) ∈ whole n T ↔ i ∈ T := by simp [whole]

theorem linear (n : I → ℕ) : lin (code n) := by
  refine ⟨mem_image.mpr ⟨∅,mem_univ _,by simp [whole]⟩,?_⟩
  intro u hu v hv
  obtain ⟨S,_,rfl⟩ := mem_image.mp hu
  obtain ⟨T,_,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨S ∆ T,mem_univ _,?_⟩
  ext ⟨i,j⟩
  simp [mem_symmDiff]

theorem size (hn : ∀ i,0 < n i) : #(code n) = 2^Fintype.card I := by
  have inj : Function.Injective (whole n) := by
    intro S T h
    ext i
    rw [← mem_whole (n:=n) S i ⟨0,hn i⟩,h,mem_whole]
  rw [code,card_image_of_injective _ inj,card_univ,Fintype.card_finset]

omit [Fintype I] [DecidableEq I] in
theorem block_sign (T : Finset I) (x : Cube (Domain n)) :
    mask (whole n T) x = ∏ i ∈ T,sign (parity _ (fun j => x ⟨i,j⟩)) := by
  simp [mask,whole,prod_sigma,parity_sign]

def first (n : I → ℕ) (j : Domain n) := decide (j.2.val = 0)

omit [Fintype I] [DecidableEq I] in
theorem shift_bit (hn : ∀ i,0 < n i) (x : Cube (Domain n)) (i : I) :
    sign (parity _ (fun j => translate (first n) x ⟨i,j⟩)) =
      -sign (parity _ (fun j => x ⟨i,j⟩)) := by
  have h : (fun j => translate (first n) x ⟨i,j⟩) =
      flip (⟨0,hn i⟩ : Fin (n i)) (fun j => x ⟨i,j⟩) := by
    funext j
    by_cases hj : j.val = 0 <;>simp [flip,translate,first,Fin.ext_iff,hj]
  rw [h,parity_flip]

theorem as_code (hn : ∀ i,0 < n i) : andParity n = test (code n) ∘ translate (first n) := by
  funext x
  simp only [Function.comp_apply,andParity,test,decide_eq_decide]
  constructor
  · intro h T hT
    obtain ⟨S,_,rfl⟩ := mem_image.mp hT
    simp [block_sign,shift_bit hn,h]
  intro h i
  have e := h (whole n {i}) (mem_image.mpr ⟨{i},mem_univ _,rfl⟩)
  rw [block_sign,prod_singleton,shift_bit hn] at e
  by_contra! he
  norm_num [he] at e

def piece (s : Finset (Domain n)) (i : I) := univ.filter (fun j => (⟨i,j⟩ : Domain n) ∈ s)

theorem weight (s : Finset (Domain n)) (T : Finset I) :
    #(whole n T ∆ s) = ∑ i,if i ∈ T then n i - #(piece s i) else #(piece s i) := by
  have eq : whole n T ∆ s = univ.sigma (fun i => if i ∈ T then (piece s i)ᶜ else piece s i) := by
    ext ⟨i,j⟩
    by_cases hi : i ∈ T <;>simp [piece,mem_symmDiff,hi]
  rw [eq,card_sigma]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;>simp [hi,card_compl]

end ParityComposition.Blocks
