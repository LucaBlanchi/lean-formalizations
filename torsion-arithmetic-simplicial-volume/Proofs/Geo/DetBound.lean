module

public import Proofs.Geo.DetNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The determinant corollary for square nonsingular cup blocks. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

open Real

variable {B : Type*} [Fintype B] {U : B → Type*}
  [∀ b, Fintype (U b)] [∀ b, DecidableEq (U b)]

lemma arithmetic (D : ∀ b, Matrix (U b) (U b) ℚ_[p]) (h : ∀ b, (D b).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (hn' : n = ∑ b, Fintype.card (U b)) :
    n * (∏ b, ‖(D b).det‖) ^ (n:ℝ)⁻¹ ≤ ∑ b, net (D b) := by
  let r := ∏ b, ‖(D b).det‖
  let t := r ^ (n:ℝ)⁻¹
  have hr : 0 < r := prod_pos fun i _ => norm_pos_iff.mpr (h i)
  have ht : 0 < t := rpow_pos_of_pos hr _
  have g : log r = n * log t := by
    unfold t
    rw [log_rpow hr,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have e := sum_le_sum (s:=univ) (fun i _ => log_det (D i) (h i) t ht)
  rw [←log_prod (fun i _ => (norm_pos_iff.mpr (h i)).ne'),sum_add_distrib,←sum_mul,
    ←Nat.cast_sum,←hn',g] at e
  have u : (n:ℝ) ≤ (∑ i, net (D i))/t := by
    rw [div_eq_mul_inv,sum_mul]
    simp only [div_eq_mul_inv] at e
    linarith
  exact (le_div_iff₀ ht).mp u

lemma det_bound (α : homology ℚ_[p] A m)
    (d : B → ℕ) (u : Function.Injective d) (v : ∀ i, d i ≤ m) (w : ∀ i j, d i % 2 = d j % 2)
    (a : ∀ i, U i → Test p X (d i)) (b : ∀ i, U i → RelTest p A (m-d i))
    (h : ∀ i, (cupMatrix α (a i) (b i)).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (hn' : n = ∑ i, Fintype.card (U i)) :
    n * (∏ i, ‖(cupMatrix α (a i) (b i)).det‖) ^ (n:ℝ)⁻¹ ≤ classVolume A α :=
  (arithmetic _ h n hn hn').trans (block_mass α d u v w a b)

end Spectrum

end CapVolume
