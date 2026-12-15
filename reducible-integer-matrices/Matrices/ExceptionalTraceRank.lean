module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public section

namespace Matrices

open Matrix Module Finset

variable {ι κ J A F : Type*} [Fintype ι] [Fintype κ] [Fintype J] [CommRing A] [Field F]

lemma exceptional_embedding_independent (b : Basis ι ℤ A) (ρ : κ → A →+* F)
    (hi : Function.Injective ρ) :
    LinearIndependent F (Matrix.of fun j i => ρ j (b i)).row := by
  have h : LinearIndependent F (fun j => (ρ j : A → F)) :=
    (linearIndependent_monoidHom A F).comp (fun j => (ρ j).toMonoidHom) fun _ _ he =>
      hi (RingHom.ext fun x => DFunLike.congr_fun he x)
  refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp h c ?_
  funext x
  have hh (i : ι) : ∑ j, c j * ρ j (b i) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, of_apply, Pi.zero_apply]
      using congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  conv_lhs => arg 2; ext j; arg 2; rw [← b.sum_repr x]
  simp only [map_sum, map_mul, map_intCast, zsmul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by
    simp_rw [mul_left_comm (c _) ((b.repr x i):F), ← mul_sum, hh, mul_zero]

lemma exceptional_weighted_rank [DecidableEq κ] (B : Matrix κ ι F)
    (hB : LinearIndependent F B.row) (w : κ → F) (hw : ∀ i, w i ≠ 0) :
    (B.transpose * diagonal w * B).rank = Fintype.card κ := by
  have h : Function.Injective B.transpose.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (by rw [Matrix.col_transpose]; exact hB)
  have he : IsUnit (diagonal w).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => hw i)
  rw [Matrix.mul_assoc, rank, mulVecLin_mul, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective B.transpose.mulVecLin h _).finrank_eq]
  exact (rank_mul_eq_right_of_isUnit_det _ _ he).trans hB.rank_matrix

theorem exceptional_trace_rank {p : ℕ} [CharP F p] (hp : Fintype.card J < p)
    (b : Basis ι ℤ A) (ρ : J → A →+* F)
    (T : Matrix ι ι F) (ht : ∀ i j, T i j = ∑ σ, ρ σ (b i * b j)) :
    T.rank = Nat.card (Set.range ρ) := by
  classical
  let R := Set.range ρ
  let : Fintype R := Set.fintypeRange ρ
  let r (σ : J) : R := ⟨ρ σ, Set.mem_range_self σ⟩
  let B : Matrix R ι F := Matrix.of fun j i => j.val (b i)
  let w (a : R) : F := ((univ.filter fun σ => r σ = a).card:ℕ)
  have hw (a : R) : w a ≠ 0 := by
    obtain ⟨σ,hσ⟩ := a.property
    have hh : r σ = a := Subtype.ext hσ
    unfold w
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
      ((card_le_univ _).trans_lt hp)
  have he : T = B.transpose * diagonal w * B := by
    ext i j
    rw [ht, Matrix.mul_apply, ← sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := r) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun a _ => ?_
    have ha (σ : J) (hσ : σ ∈ univ.filter (fun t => r t = a)) :
        ρ σ (b i * b j) = B a i * B a j := by
      rw [← (mem_filter.mp hσ).2, map_mul]
      rfl
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul, Matrix.mul_diagonal, transpose_apply]
    unfold w
    ring
  rw [he,Nat.card_eq_fintype_card]
  exact exceptional_weighted_rank B (exceptional_embedding_independent b
    (fun a : R => a.val) Subtype.val_injective) w hw

end Matrices
