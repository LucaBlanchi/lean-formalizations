module

public import Proofs.Fibres
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public noncomputable section

namespace ProfiniteFibres

abbrev Alphabet {X : Type} (S : Set (FreeGroup X)) := X ⊕ S
abbrev Source {X : Type} (S : Set (FreeGroup X)) := FreeGroup (Alphabet S)

variable {X : Type} (S : Set (FreeGroup X))

def coord₁ : Source S →* FreeGroup X :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))
def coord₂ : Source S →* FreeGroup X :=
  FreeGroup.lift (Sum.elim FreeGroup.of Subtype.val)

lemma equal_coords (b : Source S) :
    PresentedGroup.mk S (coord₁ S b) = PresentedGroup.mk S (coord₂ S b) := by
  have he : (PresentedGroup.mk S).comp (coord₁ S) = (PresentedGroup.mk S).comp (coord₂ S) := by
    apply FreeGroup.ext_hom
    rintro (x|r)
    · simp [coord₁,coord₂]
    · simp [coord₁,coord₂,PresentedGroup.one_of_mem r.property]
  exact DFunLike.congr_fun he b

lemma diagonal_hit (x : FreeGroup X) : ∃ t, coord₁ S t = x ∧ coord₂ S t = x := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨1,map_one _,map_one _⟩
  | of i => exact ⟨FreeGroup.of (.inl i),by simp [coord₁],by simp [coord₂]⟩
  | inv_of _ h => obtain ⟨t,h₁,h₂⟩ := h; exact ⟨t⁻¹,by simp [h₁],by simp [h₂]⟩
  | mul _ _ h h' =>
    obtain ⟨t,h₁,h₂⟩ := h
    obtain ⟨u,h₃,h₄⟩ := h'
    exact ⟨t*u,by simp [h₁,h₃],by simp [h₂,h₄]⟩

lemma kernel_hit : Subgroup.normalClosure S ≤ (coord₁ S).ker.map (coord₂ S) := by
  have : ((coord₁ S).ker.map (coord₂ S)).Normal := by
    constructor
    intro x hx y
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨t,_,rfl⟩ := diagonal_hit S y
    exact ⟨t*b*t⁻¹,(inferInstance : (coord₁ S).ker.Normal).conj_mem _ hb _,by simp⟩
  apply Subgroup.normalClosure_le_normal
  intro r hr
  exact ⟨FreeGroup.of (.inr ⟨r,hr⟩),by simp [coord₁],by simp [coord₂]⟩

lemma all_pairs (x y : FreeGroup X) (h : PresentedGroup.mk S x = PresentedGroup.mk S y) :
    ∃ b, coord₁ S b = x ∧ coord₂ S b = y := by
  have hk : x⁻¹*y ∈ Subgroup.normalClosure S := PresentedGroup.mk_eq_one_iff.mp (by simp [h])
  obtain ⟨b,hb,hb'⟩ := kernel_hit S hk
  obtain ⟨t,ht,ht'⟩ := diagonal_hit S x
  exact ⟨t*b,by rw [map_mul,ht,MonoidHom.mem_ker.mp hb,mul_one],by simp [ht',hb']⟩

def canonical (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
    (hi : Invisible (PresentedGroup S)) : Input (Source S) (FreeGroup X) (PresentedGroup S) :=
  ⟨PresentedGroup.mk S,PresentedGroup.mk_surjective S,hc,hi,coord₁ S,coord₂ S,
    equal_coords S,all_pairs S⟩

end ProfiniteFibres
