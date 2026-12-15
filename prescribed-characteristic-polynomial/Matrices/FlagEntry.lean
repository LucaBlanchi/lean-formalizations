module

public import Matrices.FrobEntry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section


namespace Matrices
open Matrix
noncomputable section
variable {n r : ℕ} (l : Fin n → Fin r)

abbrev FlagEntry := {p : Fin n × Fin n // l p.1 ≤ l p.2}

def entryMat {K : Type*} [Zero K] (v : FlagEntry l → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if h : l i ≤ l j then v ⟨(i,j),h⟩ else 0

def flagEntryTransport (R S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (FlagEntry l) (FlagEntry l) ℝ :=
  Matrix.of fun a b => R a.val.1 b.val.1 * S b.val.2 a.val.2

theorem entryMat_sum (g : Fin n → Fin n → ℝ → ℝ) (hg : ∀ i j, g i j 0 = 0)
    (v : FlagEntry l → ℝ) :
    (∑ i, ∑ j, g i j (entryMat l v i j)) = ∑ a, g a.val.1 a.val.2 (v a) := by
  let f (p : Fin n × Fin n) := g p.1 p.2 (entryMat l v p.1 p.2)
  rw [← Fintype.sum_prod_type f]
  calc
    _ = ∑ p : Fin n × Fin n with l p.1 ≤ l p.2, f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : l p.1 ≤ l p.2 <;> simp [h,f,entryMat,hg]
    _ = _ := by
      rw [Finset.sum_subtype (p := fun p : Fin n × Fin n => l p.1 ≤ l p.2) _ (by simp) f]
      exact Finset.sum_congr rfl fun a _ => by simp [f,entryMat,a.property]

theorem entryMat_norm (v : FlagEntry l → ℝ) :
    frob (entryMat l v) = ‖WithLp.toLp 2 v‖ := by
  apply (sq_eq_sq₀ (frob_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frob_sq]
  exact entryMat_sum l (fun _ _ x => x^2) (by simp) v

theorem entryMat_transport (hl : Monotone l) {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) (v : FlagEntry l → ℝ) :
    entryMat l (flagEntryTransport l R S *ᵥ v) = R * entryMat l v * S := by
  ext i j
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, entryMat_sum l (fun a b x => R i a * x * S b j) (by simp)]
  simp only [entryMat, Matrix.of_apply, Matrix.mulVec, dotProduct, flagEntryTransport]
  split
  · exact Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_cases h₁ : i ≤ a.val.1
    · have h₂ : j < a.val.2 := lt_of_not_ge fun h₂ => h ((hl h₁).trans (a.property.trans (hl h₂)))
      rw [hS h₂,mul_zero]
    · rw [hR (lt_of_not_ge h₁),zero_mul,zero_mul]

theorem flagEntryTransport_det {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) :
    (flagEntryTransport l R S).det = ∏ a : FlagEntry l, R a.val.1 a.val.1 * S a.val.2 a.val.2 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (FlagEntry l))]
  · simp [flagEntryTransport]
  · intro σ _ hn
    suffices h : (∏ i, flagEntryTransport l R S (σ i) i) = 0 by rw [h, smul_zero]
    by_contra hp
    have hh := Finset.prod_ne_zero_iff.mp hp
    have hr (a : FlagEntry l) (_ : a ∈ Finset.univ) : (σ a).val.1.val ≤ a.val.1.val := by
      by_contra! h
      exact hh a (Finset.mem_univ _) (mul_eq_zero_of_left (hR (show a.val.1 < (σ a).val.1 from h)) _)
    have hs (a : FlagEntry l) (_ : a ∈ Finset.univ) : a.val.2.val ≤ (σ a).val.2.val := by
      by_contra! h
      exact hh a (Finset.mem_univ _) (mul_eq_zero_of_right _ (hS (show (σ a).val.2 < a.val.2 from h)))
    apply hn
    ext a
    · exact (Finset.sum_eq_sum_iff_of_le hr).mp (Equiv.sum_comp σ (fun a => a.val.1.val)) a (Finset.mem_univ _)
    · exact ((Finset.sum_eq_sum_iff_of_le hs).mp (Equiv.sum_comp σ (fun a => a.val.2.val)).symm a
        (Finset.mem_univ _)).symm
  · simp

end
end Matrices
