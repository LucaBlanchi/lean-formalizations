module

public import Matrices.PrescribedRealization
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix MeasureTheory
noncomputable section

private theorem realization_fin {n a : ℕ} (ha : 0 < a)
    {V H : Fin (n+1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, MeasurableSpace (H i)] (p : Fin (n+1) → ℝ[X])
    (μ : ∀ i,Measure (H i)) [∀ i,SigmaFinite (μ i)]
    (f : ∀ i,V i → V i) (l : ∀ i,H i → V i → V i)
    (h : ∀ i,Realization (p i) a (μ i) (f i) (l i)) :
    Realization (∏ i,p i) a (Measure.pi μ) (fun x i => f i (x i))
      (fun z x i => l i (z i) (x i)) := by
  induction n with
  | zero =>
    let _ : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.prod_unique]
    let w : (∀ i,V i) ≃ₗ[ℝ] V default :=
      { toEquiv := Equiv.piUnique V
        map_add' := by intros;rfl
        map_smul' := by intros;rfl }
    exact (h default).pull w (measurePreserving_piUnique μ) (by intros;rfl) (by intros;rfl)
  | succ n ih =>
    let i : Fin (n+2) := 0
    rw [i.prod_univ_succAbove]
    let w : (∀ j,V j) ≃ₗ[ℝ] V i × (∀ j,V (i.succAbove j)) :=
      { toEquiv := (Fin.insertNthEquiv V i).symm
        map_add' := by intros;rfl
        map_smul' := by intros;rfl }
    have ht := ih (V := fun j => V (i.succAbove j)) (H := fun j => H (i.succAbove j))
      (fun j => p (i.succAbove j)) (fun j => μ (i.succAbove j))
      (fun j => f (i.succAbove j)) (fun j => l (i.succAbove j))
      (fun j => h (i.succAbove j))
    exact ((h i).prod ha ht).pull w (measurePreserving_piFinSuccAbove μ i)
      (by intros;rfl) (by intros;rfl)

theorem Realization.pi {ι : Type} [Fintype ι] [Nonempty ι] {a : ℕ} (ha : 0 < a)
    {V H : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, MeasurableSpace (H i)] (p : ι → ℝ[X])
    (μ : ∀ i,Measure (H i)) [∀ i,SigmaFinite (μ i)]
    (f : ∀ i,V i → V i) (l : ∀ i,H i → V i → V i)
    (h : ∀ i,Realization (p i) a (μ i) (f i) (l i)) :
    Realization (∏ i,p i) a (Measure.pi μ) (fun x i => f i (x i))
      (fun z x i => l i (z i) (x i)) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e := (Fintype.equivFinOfCardEq hn).symm
  rw [← e.prod_comp p]
  have ht := realization_fin ha (V := fun i => V (e i)) (H := fun i => H (e i))
    (fun i => p (e i)) (fun i => μ (e i)) (fun i => f (e i)) (fun i => l (e i))
    (fun i => h (e i))
  exact ht.pull (LinearEquiv.piCongrLeft ℝ V e).symm (measurePreserving_piCongrLeft μ e).symm
    (by intros;rfl) (by intros;rfl)
end
end Matrices.Prescribed
