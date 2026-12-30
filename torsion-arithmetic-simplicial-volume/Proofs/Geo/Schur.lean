module

public import Proofs.Geo.Definitions
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block

/-! A nonarchimedean determinant estimate for arbitrary real thresholds. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

omit [Fintype I] in lemma norm_sum_max (s : Finset I) (f : I → ℚ_[p]) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s e ih =>
    rw [sum_insert e]
    exact (Padic.nonarchimedean _ _).trans (max_le (h _ (mem_insert_self _ _))
      (ih fun _ g => h _ (mem_insert_of_mem g)))

lemma det_weighted [DecidableEq I] (M : Matrix I I ℚ_[p]) (a b : I → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ a i * b j) (u : ∀ i, 0 ≤ a i) (v : ∀ i, 0 ≤ b i) :
    ‖M.det‖ ≤ (∏ i, a i) * ∏ j, b j := by
  rw [det_apply]
  apply norm_sum_max _ _ (mul_nonneg (prod_nonneg fun i _ => u i) (prod_nonneg fun i _ => v i))
  intro σ _
  have g : ‖∏ i, M (σ i) i‖ ≤ (∏ i, a i) * ∏ j, b j := by
    rw [norm_prod,←Equiv.prod_comp σ a,←prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using g

lemma schur_bound [DecidableEq I] (F : Matrix I J ℚ_[p]) (G : Matrix J I ℚ_[p]) (c : J → ℚ_[p])
    (hf : ∀ i j, ‖F i j‖ ≤ 1) (hg : ∀ j i, ‖G j i‖ ≤ 1) (t : ℝ) (ht : 0 < t) :
    ‖(F * (diagonal c * G)).det‖ ≤
      (∏ j, max 1 (‖c j‖ / t)) * t^(Fintype.card I) := by
  let a : I ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun j => max 1 (‖c j‖ / t))
  let b : I ⊕ J → ℝ := Sum.elim (fun _ => t) (fun _ => 1)
  have ha (x : I ⊕ J) : 0 ≤ a x := by cases x <;> simp [a]
  have hb (x : I ⊕ J) : 0 ≤ b x := by cases x <;> simp [b,ht.le]
  let M := Matrix.fromBlocks (0 : Matrix I I ℚ_[p]) (-F) (diagonal c * G) 1
  have g : ∀ i j, ‖M i j‖ ≤ a i * b j := by
    rintro (i|i) (j|j)
    · simp [M,a,b,ht.le]
    · simpa [M,a,b] using hf i j
    · simp only [M,fromBlocks_apply₂₁,diagonal_mul,norm_mul,a,b,Sum.elim_inr,Sum.elim_inl]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg i j)).trans
        ((div_le_iff₀ ht).mp (le_max_right _ _))
    simp only [M,fromBlocks_apply₂₂,one_apply,a,b,Sum.elim_inr,mul_one]
    split <;> simp
  simpa [M,det_fromBlocks_one₂₂,Fintype.prod_sum_type,a,b] using det_weighted M a b g ha hb

end CapVolume
