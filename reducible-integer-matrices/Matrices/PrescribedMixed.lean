module

public import Matrices.PrescribedRealizationPi
public import Matrices.PrescribedRealizationRoots

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty (ι ⊕ κ)]

abbrev MixedVec (ι κ : Type) (a : ℕ) := (ι → Fin a → ℝ) × (κ → Fin a → ℂ)
abbrev MixedGroup (ι κ : Type) (a : ℕ) := (ι → GL (Fin a) ℝ) × (κ → GL (Fin a) ℂ)

def mixedAct {a : ℕ} (h : MixedGroup ι κ a) (x : MixedVec ι κ a) : MixedVec ι κ a :=
  (fun i => (h.1 i).val *ᵥ x.1 i, fun j => (h.2 j).val *ᵥ x.2 j)

def mixedScale {a : ℕ} (α : ι → ℝ) (z : κ → ℂ) (x : MixedVec ι κ a) : MixedVec ι κ a :=
  (fun i => α i • x.1 i, fun j => z j • x.2 j)

def mixedPol (α : ι → ℝ) (z : κ → ℂ) :=
  ∏ i : ι ⊕ κ,Sum.elim (fun i => X-C (α i)) (fun j => quadratic (z j).re (-(z j).im)) i

def mixedHaar (ι κ : Type) [Fintype ι] [Fintype κ] (a : ℕ) : Measure (MixedGroup ι κ a) :=
  (Measure.pi (fun _ : ι => realGLHaar (Fin a))).prod (Measure.pi (fun _ : κ => complexGLHaar a))

theorem mixed_realization {a : ℕ} (ha : 0 < a) (α : ι → ℝ) (z : κ → ℂ)
    (hz : ∀ j,(z j).im ≠ 0) :
    Realization (mixedPol α z) a (mixedHaar ι κ a) (mixedScale α z) mixedAct := by
  let V : ι ⊕ κ → Type := Sum.elim (fun _ => Fin a → ℝ) (fun _ => Fin a → ℂ)
  let H : ι ⊕ κ → Type := Sum.elim (fun _ => GL (Fin a) ℝ) (fun _ => GL (Fin a) ℂ)
  let _ : ∀ i,AddCommGroup (V i) := by
    rintro (i|i)
    · exact (inferInstance : AddCommGroup (Fin a → ℝ))
    exact (inferInstance : AddCommGroup (Fin a → ℂ))
  let _ : ∀ i,Module ℝ (V i) := by
    rintro (i|i)
    · exact (inferInstance : Module ℝ (Fin a → ℝ))
    exact (inferInstance : Module ℝ (Fin a → ℂ))
  let _ : ∀ i,MeasurableSpace (H i) := by
    rintro (i|i)
    · exact (inferInstance : MeasurableSpace (GL (Fin a) ℝ))
    exact (inferInstance : MeasurableSpace (GL (Fin a) ℂ))
  let μ : ∀ i,Measure (H i) := by
    rintro (i|i)
    · exact realGLHaar (Fin a)
    exact complexGLHaar a
  let _ : ∀ i,SigmaFinite (μ i) := by
    rintro (i|i)
    · exact (inferInstance : SigmaFinite (realGLHaar (Fin a)))
    exact (inferInstance : SigmaFinite (complexGLHaar a))
  let f : ∀ i,V i → V i := by
    rintro (i|i)
    · exact fun x : Fin a → ℝ => α i • x
    exact fun x : Fin a → ℂ => z i • x
  let l : ∀ i,H i → V i → V i := by
    rintro (i|i)
    · exact fun (h : GL (Fin a) ℝ) (x : Fin a → ℝ) => h.val *ᵥ x
    exact fun (h : GL (Fin a) ℂ) (x : Fin a → ℂ) => h.val *ᵥ x
  let p := Sum.elim (fun i => X-C (α i)) (fun j => quadratic (z j).re (-(z j).im))
  have hr := Realization.pi (V := V) (H := H) ha p μ f l (by
    rintro (i|i)
    · exact Realization.real a (α i)
    exact Realization.complex a (z i) (hz i))
  let w : MixedVec ι κ a ≃ₗ[ℝ] (∀ i,V i) :=
    { toEquiv := (Equiv.sumPiEquivProdPi V).symm
      map_add' := by intros;funext i;cases i <;> rfl
      map_smul' := by intros;funext i;cases i <;> rfl }
  exact hr.pull w (measurePreserving_sumPiEquivProdPi_symm (X := H) μ)
    (by intros;funext i;cases i <;> rfl) (by intros;funext i;cases i <;> rfl)
end
end Matrices.Prescribed
