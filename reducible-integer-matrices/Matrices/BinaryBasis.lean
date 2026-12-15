module

public import Matrices.BinaryReduction
public import Matrices.ReducedExistence
public import Mathlib.Data.Set.Card

@[expose] public section


namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_binary_reduced [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (hs : span ℝ (L : Set E) = ⊤) (hd : finrank ℝ E = 2) :
    ∃ u v : E, BinaryReduced u v ∧ span ℤ ({u,v} : Set E) = L := by
  obtain ⟨x,hx,hx0,hm⟩ := has_minimal_vector L hs (by omega)
  have := FiniteDimensional.proper ℝ E
  have := projected_discrete L x hx
  obtain ⟨v,_,_,_,hv,hspan⟩ := exists_reduced_frame (n := 1) (L.map (dropLine x))
    (projected_full L x hs) (projected_dim x hd hx0)
  obtain ⟨y,t,ht,hy,hli,hgen⟩ := lift_reduced_basis L hx hx0 hm hv hspan
  have he : Set.range (Fin.cons x y : Fin 2 → E) = ({x,y 0} : Set E) := by
    ext z
    simp [Fin.exists_fin_succ,eq_comm]
  rw [he] at hgen
  refine ⟨x,y 0,⟨hx0,?_,hm _ ?_ ?_⟩,hgen⟩
  · have ho : inner ℝ x (v 0 : E) = 0 := (v 0).property x (mem_span_singleton_self x)
    rw [hy,inner_add_right,ho,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq,
      abs_mul,abs_of_nonneg (sq_nonneg ‖x‖)]
    linarith [mul_le_mul_of_nonneg_right (ht 0) (sq_nonneg ‖x‖)]
  · rw [← hgen]
    exact subset_span (by simp)
  · exact hli.ne_zero (Fin.succ 0)

def binaryBases (L : Submodule ℤ E) : Set (E × E) :=
  {p | BinaryReduced p.1 p.2 ∧ span ℤ ({p.1,p.2} : Set E) = L}

variable {u v : E}

omit [InnerProductSpace ℝ E] in
private theorem span_neg_first (u v : E) :
    span ℤ ({-u,v} : Set E) = span ℤ ({u,v} : Set E) := by
  ext x
  rw [mem_span_pair,mem_span_pair]
  constructor <;> rintro ⟨a,b,rfl⟩ <;> exact ⟨-a,b,by simp⟩

omit [InnerProductSpace ℝ E] in
private theorem span_neg_second (u v : E) :
    span ℤ ({u,-v} : Set E) = span ℤ ({u,v} : Set E) := by
  ext x
  rw [mem_span_pair,mem_span_pair]
  constructor <;> rintro ⟨a,b,rfl⟩ <;> exact ⟨a,-b,by simp⟩

theorem BinaryStrict.bases (h : BinaryStrict u v) :
    binaryBases (span ℤ ({u,v} : Set E)) = ({u,-u} : Set E) ×ˢ ({v,-v} : Set E) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨h',he⟩
    exact h.unique_signs h' he.symm
  · rintro ⟨(rfl|hy),(rfl|hz)⟩
    · exact ⟨h.reduced,rfl⟩
    · change y = -v at hz
      subst y
      exact ⟨⟨h.nz,by simpa using h.strip.le,by simpa using h.length.le⟩,span_neg_second _ _⟩
    · change x = -u at hy
      subst x
      exact ⟨⟨neg_ne_zero.mpr h.nz,by simpa using h.strip.le,by simpa using h.length.le⟩,
        span_neg_first _ _⟩
    · change x = -u at hy
      change y = -v at hz
      subst x y
      exact ⟨⟨neg_ne_zero.mpr h.nz,by simpa using h.strip.le,by simpa using h.length.le⟩,
        (span_neg_first _ _).trans (span_neg_second _ _)⟩

theorem BinaryStrict.four_bases (h : BinaryStrict u v) :
    (binaryBases (span ℤ ({u,v} : Set E))).ncard = 4 := by
  have h₁ : u ≠ -u := by
    intro he
    have hh := congrArg (inner ℝ u) he
    rw [inner_neg_right,real_inner_self_eq_norm_sq] at hh
    linarith [sq_pos_of_pos (norm_pos_iff.mpr h.nz)]
  have h₂ : v ≠ -v := by
    intro he
    have hh := congrArg (inner ℝ v) he
    rw [inner_neg_right,real_inner_self_eq_norm_sq] at hh
    linarith [sq_pos_of_pos ((norm_nonneg u).trans_lt h.length)]
  rw [h.bases,Set.ncard_prod,Set.ncard_pair h₁,Set.ncard_pair h₂]

end Matrices
