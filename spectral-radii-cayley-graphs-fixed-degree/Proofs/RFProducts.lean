module
public import Proofs.FiniteWheel
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Monoid.CoprodI
variable {m : ℕ} {H : Type} [Group H]

/-- On a finite patch, keep a factor orbit if it is complete and otherwise
fix its points. The resulting action is still multiplicative on that factor. -/
def whole (A : Set (Free m G)) (i : Fin m) (x : Free m G) := ∀ g : G, embed i g * x ∈ A

def part (A : Set (Free m G)) (i : Fin m) (g : G) (x : A) : A :=
  if h : whole A i x then ⟨_,h g⟩ else x

theorem part_mul (A : Set (Free m G)) (i : Fin m) (g h : G) (x : A) :
    part A i (g*h) x = part A i g (part A i h x) := by
  by_cases e : whole A i x
  · have h' : whole A i (embed i h * x.val) := by
      intro k
      simpa only [map_mul,mul_assoc] using e (k*h)
    apply Subtype.ext
    simp [part,e,h',map_mul,mul_assoc]
  · simp [part,e]

theorem part_one (A : Set (Free m G)) (i : Fin m) (x : A) : part A i 1 x = x := by
  apply Subtype.ext
  unfold part
  split <;> simp

def patch (A : Set (Free m G)) (i : Fin m) : G →* Equiv.Perm A where
  toFun g := ⟨part A i g,part A i g⁻¹,
    fun x => by rw [← part_mul,inv_mul_cancel,part_one],
    fun x => by rw [← part_mul,mul_inv_cancel,part_one]⟩
  map_one' := Equiv.ext (part_one A i)
  map_mul' g h := Equiv.ext (part_mul A i g h)

def partialAction (A : Set (Free m G)) : Free m G →* Equiv.Perm A :=
  lift (M := fun _ : Fin m => G) (patch A)

theorem patch_set [Finite G] (g : Free m G) :
    ∃ B : Set (Free m G), B.Finite ∧ 1 ∈ B ∧ ∀ A : Set (Free m G), B ⊆ A →
      ∀ x : A, x.val = 1 → (partialAction A g x).val = g := by
  induction g using induction_left with
  | one => exact ⟨{1},finite_singleton _,by simp,by simp⟩
  | @mul i g y ih =>
    obtain ⟨B,hB,h1,hb⟩ := ih
    let V := range (fun z : G => embed i z * y)
    refine ⟨B ∪ V,hB.union (finite_range _),Or.inl h1,?_⟩
    intro A ha x hx
    have e := hb A (Subset.trans (subset_union_left) ha) x hx
    let u := partialAction A y x
    have hu : whole A i u := fun z => ha (Or.inr ⟨z,by rw [show u.val = y from e]⟩)
    rw [map_mul,Equiv.Perm.mul_apply]
    have eq : partialAction A (embed i g) = patch A i g := lift_of _ _
    erw [eq]
    change (part A i g u).val = embed i g * y
    rw [part,dite_eq_left hu]
    exact congrArg (embed i g * ·) e

theorem free_finite [Finite G] : Group.ResiduallyFinite (Free m G) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  obtain ⟨A,ha,h1,h⟩ := patch_set g
  have : Finite A := ha
  refine ⟨_,inferInstance,inferInstance,partialAction A,?_⟩
  intro he
  have hh := h A (Subset.refl _) ⟨1,h1⟩ rfl
  rw [he] at hh
  exact hg hh.symm

def factors (m : ℕ) (f : G →* H) : Free m G →* Free m H :=
  lift (M := fun _ : Fin m => G) (fun i => (embed i).comp f)

theorem preserves (f : G →* H) (w : Path m G)
    (h : ∀ a ∈ w.toList, f a.2 ≠ 1) :
    (Word.equiv (factors m f w.prod)).fstIdx = w.fstIdx := by
  induction w using Word.consRecOn with
  | empty => rw [Word.prod_empty,map_one];simp [Word.equiv];rfl
  | cons i g w hn hg ih =>
    have h1 : f g ≠ 1 := h ⟨i,g⟩ (by simp [Word.cons])
    have h2 := ih (fun a ha => h a (by simp [Word.cons,ha]))
    have h3 : (Word.equiv (factors m f w.prod)).fstIdx ≠ some i := h2 ▸ hn
    erw [Word.prod_cons,map_mul,show factors m f (embed i g) = embed i (f g) from lift_of _ _,
      Word.fstIdx_cons]
    have e : Word.equiv (embed i (f g) * factors m f w.prod) =
        Word.cons (f g) (Word.equiv (factors m f w.prod)) h3 h1 := by
      rw [Word.cons_eq_smul]
      exact mul_smul (embed i (f g)) (factors m f w.prod) (Word.empty : Path m H)
    rw [e,Word.fstIdx_cons]

theorem free_rf [Group.ResiduallyFinite G] : Group.ResiduallyFinite (Free m G) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  let w := Word.equiv g
  have e : w.prod = g := Word.equiv.symm_apply_apply g
  have ne : w.fstIdx ≠ none := by
    intro he
    have hw : w.toList = [] := by simpa [Word.fstIdx] using he
    have hi : w = Word.empty := Word.ext hw
    rw [hi,Word.prod_empty] at e
    exact hg e.symm
  obtain ⟨H,_,_,f,hf⟩ := simultaneous _ ((w.toList.finite_toSet).image fun a => a.2)
  have he := preserves f w (fun a ha => hf a.2 ⟨a,ha,rfl⟩ (w.ne_one a ha))
  rw [e] at he
  have hn : factors m f g ≠ 1 := by
    intro h
    rw [h] at he
    apply ne
    rw [← he]
    simp [Word.equiv,Word.fstIdx,Word.empty]
  have : Group.ResiduallyFinite (Free m H) := free_finite
  obtain ⟨K,_,_,p,hp⟩ := finite_test _ hn
  exact ⟨_,inferInstance,inferInstance,p.comp (factors m f),hp⟩

end
end SpectralRadii.Walk
