module

public import Proofs.Geo.MassBound
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The determinant bound and an arithmetic–geometric mean inequality for spectra. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

variable [DecidableEq I]

lemma Smith.card {D : Matrix I I ℚ_[p]} {z : J → ℚ_[p]} (s : Smith D z)
    (h : D.det ≠ 0) : (univ.filter (fun j => z j ≠ 0)).card = Fintype.card I := by
  obtain ⟨U,V,_,_,e⟩ := s.extract
  obtain ⟨W,T,_,_,f⟩ := s.assemble
  rw [←Fintype.card_subtype,←rank_diagonal,←rank_of_det_ne_zero h]
  apply le_antisymm
  · rw [←e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [f]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

lemma Smith.product {D : Matrix I I ℚ_[p]} {z : J → ℚ_[p]} (s : Smith D z)
    (h : D.det ≠ 0) : ‖D.det‖ ≤ ∏ j ∈ univ.filter (fun j => z j ≠ 0), ‖z j‖ := by
  let S := univ.filter (fun j => z j ≠ 0)
  let T := insert 1 (S.image (fun j => ‖z j‖))
  let t := T.min' (insert_nonempty _ _)
  have ht : 0 < t := by
    have e : t ∈ T := min'_mem _ _
    rcases mem_insert.mp e with e|e
    · exact e.symm ▸ zero_lt_one
    obtain ⟨j,g,e⟩ := mem_image.mp e
    exact e ▸ norm_pos_iff.mpr (mem_filter.mp g).2
  obtain ⟨F,G,u,v,w⟩ := s.assemble
  have b := schur_bound F G z u v t ht
  rw [←w] at b
  refine b.trans (le_of_eq ?_)
  rw [←prod_subset (subset_univ S) (f:=fun i => max 1 (‖z i‖ / t)) (fun i _ e => by
    have : z i = 0 := by simpa [S] using e
    simp [this]),←s.card h,←prod_const,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have q : t ≤ ‖z i‖ := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  rw [max_eq_right ((one_le_div ht).mpr q),div_mul_cancel₀ _ ht.ne']

open Real

lemma log_det (D : Matrix I I ℚ_[p]) (h : D.det ≠ 0) (t : ℝ) (ht : 0 < t) :
    log ‖D.det‖ ≤ Fintype.card I * (log t - 1) + net D / t := by
  obtain ⟨J,inst,z,s,e⟩ := net_spec D
  let S := univ.filter (fun j => z j ≠ 0)
  have q (j : J) (hj : j ∈ S) : 0 < ‖z j‖ := norm_pos_iff.mpr (mem_filter.mp hj).2
  have u := log_le_log (norm_pos_iff.mpr h) (s.product h)
  rw [log_prod (fun j hj => (q j hj).ne')] at u
  apply u.trans
  rw [←e,←sum_subset (subset_univ S) (f:=fun i => ‖z i‖) (fun i _ e => by simp [show z i = 0 by simpa [S] using e]),
    ←s.card h,←nsmul_eq_mul,←sum_const,div_eq_mul_inv,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have a := log_le_sub_one_of_pos (div_pos (q j hj) ht)
  rw [log_div (q j hj).ne' ht.ne'] at a
  rw [←div_eq_mul_inv]
  linarith

end Spectrum

end CapVolume
