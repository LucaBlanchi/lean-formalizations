module

public import Mathlib.Algebra.BigOperators.Expect
public import Proofs.Signs

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open Finset
open scoped Classical BigOperators
noncomputable section

variable {X : Type} {n : ℕ} {f : C X n}

abbrev choices (w : Fin n → Finset X) := ∀ i, ↥(w i)

def average (f : C X n) : C (Finset X) n := fun w =>
  𝔼 y : choices w, f (fun i => (y i).val)

theorem choices_nonempty {w : Fin n → Finset X} (h : ∀ i, (w i).Nonempty) :
    Nonempty (choices w) :=
  ⟨fun i => ⟨(h i).choose,(h i).choose_spec⟩⟩

theorem average_bound {w : Fin n → Finset X} (h : ∀ i, (w i).Nonempty) {D : ℝ}
    (hb : ∀ t, |f t| ≤ D) : |average f w| ≤ D := by
  have := choices_nonempty h
  unfold average
  exact abs_le.mpr ⟨le_expect univ_nonempty (fun _ _ => (abs_le.mp (hb _)).1),
    expect_le univ_nonempty (fun _ _ => (abs_le.mp (hb _)).2)⟩

theorem average_const {w : Fin n → Finset X} (h : ∀ i, (w i).Nonempty) {D : ℝ}
    (he : ∀ t, (∀ i, t i ∈ w i) → f t = D) : average f w = D := by
  have := choices_nonempty h
  unfold average
  exact (expect_congr rfl fun y _ => he _ (fun i => (y i).property)).trans (Fintype.expect_const _)

theorem average_witness {w : Fin n → Finset X} (h : average f w ≠ 0) :
    ∃ t, (∀ i, t i ∈ w i) ∧ f t ≠ 0 := by
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_expect_ne_zero h
  exact ⟨_,fun i => (y i).property,hy⟩

theorem average_linear (f g : C X n) (r : ℝ) :
    average (r • f + g) = r • average f + average g := by
  funext w
  simp only [average,Pi.add_apply,Pi.smul_apply,smul_eq_mul,expect_add_distrib,mul_expect]

theorem average_alt (ha : alt f) : alt (average f) := by
  intro t σ
  unfold average
  rw [mul_expect,eq_comm]
  exact Fintype.expect_equiv (Equiv.piCongrLeft (fun i => ↥(t i)) σ).symm _ _
    (fun y => (ha (fun i => (y i).val) σ).symm)

theorem average_face {w : Fin (n+1) → Finset X} (h : ∀ i, (w i).Nonempty) (i : Fin (n+1))
    (f : C X n) :
    (𝔼 y : choices w, f (face (fun j => (y j).val) i)) = average f (face w i) := by
  have : Nonempty ↥(w i) := ⟨⟨(h i).choose,(h i).choose_spec⟩⟩
  let e := Fin.insertNthEquiv (fun j => ↥(w j)) i
  calc
    _ = 𝔼 y : ↥(w i) × choices (face w i), f (fun j => (y.2 j).val) :=
      Fintype.expect_equiv e.symm _ _ (by intro; rfl)
    _ = _ := by
      rw [← univ_product_univ,expect_product]
      exact Fintype.expect_const (ι := ↥(w i)) (average f (face w i))

theorem average_d {w : Fin (n+1) → Finset X} (h : ∀ i, (w i).Nonempty) (f : C X n) :
    average (d f) w = d (average f) w := by
  unfold average d
  rw [expect_sum_comm]
  exact sum_congr rfl (fun i _ => by rw [← mul_expect,average_face h];rfl)

end
end ZeroSeminorm.Diagonal.Amalgam
