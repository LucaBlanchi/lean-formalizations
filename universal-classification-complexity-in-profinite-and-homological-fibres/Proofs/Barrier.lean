module

public import Proofs.TrackMap

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Track
open Multiplicative SemidirectProduct
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

variable (P : B → Prop) (χ : ℤ → Bool)

def paint : W B →* FreeGroup (B ⊕ Bool) :=
  FreeGroup.lift <| Sum.elim (fun v => if P v then 1 else FreeGroup.of (.inl v))
    (Sum.elim (fun x => FreeGroup.of (.inr (χ x))) (fun y => FreeGroup.of (.inr (χ y))))

def barrier : Subgroup (World B) := (paint P χ).ker.map inl

lemma barrier_iff (x : World B) :
    x ∈ barrier P χ ↔ x.right = 1 ∧ paint P χ x.left = 1 := by
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact ⟨rfl,hm⟩
  rintro ⟨h,h'⟩
  exact ⟨x.left,h',SemidirectProduct.ext rfl h.symm⟩

lemma barrier_q {v : B} (h : P v) : inl (q v) ∈ barrier P χ := by
  rw [barrier_iff]
  exact ⟨rfl,by simp [q,paint,h]⟩

omit [AddCommGroup B] in
lemma paint_delta (v : ℤ × ℤ) : paint P χ (δ B v) = 1 ↔ χ v.1 = χ v.2 := by
  simp [δ,l,r,paint,mul_inv_eq_one,FreeGroup.of_injective.eq_iff]

lemma barrier_delta (v : ℤ × ℤ) : inl (δ B v) ∈ barrier P χ ↔ χ v.1 = χ v.2 := by
  rw [barrier_iff,left_inl,right_inl,paint_delta,and_iff_right rfl]

def erase (p : A → Prop) : FreeGroup A →* FreeGroup A :=
  FreeGroup.lift (fun x => if p x then 1 else FreeGroup.of x)

def strip : FreeGroup (B ⊕ Bool) →* FreeGroup B :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

variable (f : Port A B) (s : A →+ ℤ × ℤ) (b : Bool)

lemma strip_paint : strip.comp ((paint P χ).comp (send f s b)) =
    (FreeGroup.map f).comp (erase (P ∘ f)) := by
  ext x
  by_cases h : P (f x) <;> cases b <;> simp [strip,erase,paint,q,δ,l,r,h]

def Clean := ∀ x, P (f x) → b = true → χ (s x).1 = χ (s x).2

lemma paint_erase (h : Clean P χ f s b) :
    ((paint P χ).comp (send f s b)).comp (erase (P ∘ f)) = (paint P χ).comp (send f s b) := by
  ext x
  by_cases hp : P (f x)
  · have hq : paint P χ (q (f x)) = 1 := by simp [paint,q,hp]
    cases b
    · simp [erase,hp,hq]
    · have hδ := (paint_delta P χ (B := B) (s x)).mpr (h x hp rfl)
      simp [erase,hp,hq,hδ]
  simp [erase,hp]

lemma embed_mem (h : Clean P χ f s b) (x : Domain A) :
    embed f s b x ∈ barrier P χ ↔ x.right = 1 ∧ erase (P ∘ f) x.left = 1 := by
  rw [barrier_iff]
  change forward f s x.right = 1 ∧ paint P χ (send f s b x.left) = 1 ↔ _
  constructor
  · rintro ⟨hr,hl⟩
    have hi : Function.Injective (forward f s) := fun _ _ he =>
      Multiplicative.toAdd.injective (f.inj (congrArg (fun z : Multiplicative (Ax B) => z.toAdd.1) he))
    refine ⟨hi (hr.trans (map_one _).symm),FreeGroup.map_injective f.one_one ?_⟩
    have e := DFunLike.congr_fun (strip_paint P χ f s b) x.left
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,hl,map_one] at e
    exact e.symm.trans (map_one _).symm
  rintro ⟨hr,hl⟩
  refine ⟨by rw [hr,map_one],?_⟩
  have e := DFunLike.congr_fun (paint_erase P χ f s b h) x.left
  rw [MonoidHom.comp_apply,hl,map_one] at e
  exact e.symm

end Track

end ProfiniteFibres.Machine
