module

public import Matrices.HeightMinima
public import Matrices.CoverLast

@[expose] public section


namespace Matrices
open Submodule Module

/-- A nonzero lattice vector with a product bound against the last minimum. -/
theorem section_short_product {n : ℕ} (P : Submodule ℚ (Fin n → ℚ)) {d : ℕ}
    (hd : finrank ℚ P = d+1) :
    ∃ x : euclideanSpan P, x ∈ euclideanSection P ∧ x ≠ 0 ∧
      ‖x‖^d * successive (euclideanSection P) d ≤
        ((d+1:ℕ):ℝ)^d * (2:ℝ)^((d+1)*2*d) *
          ((((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^(d+1) * rationalHeight P) := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced P
  have hdim := (euclideanSpan_finrank P).trans hd
  let i : Fin (finrank ℚ P) := ⟨0,by omega⟩
  have hi : v i ≠ 0 := hv.ne_zero i
  have hm := h.norm_le_last hv i
  have hfirst := (h.minima hv i).1
  have hvb : ‖v i‖ ≤ (d+1:ℕ)* (2:ℝ)^(d+1)*2^(d+1)*successive (euclideanSection P) 0 := by
    have hb := h.norm_v_le i
    rw [hs] at hfirst
    rw [div_le_iff₀ (by positivity)] at hfirst
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hfirst (by positivity))
    simpa only [hd,mul_assoc,mul_comm,mul_left_comm] using hb'
  have hprod : successive (euclideanSection P) 0 ^ d * successive (euclideanSection P) d ≤
      ∏ j : Fin (d+1), successive (euclideanSection P) j.val := by
    rw [Fin.prod_univ_castSucc]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_section_successive P (by omega)))
    have hc : successive (euclideanSection P) 0 ^ d = ∏ _j : Fin d, successive (euclideanSection P) 0 := by simp
    rw [hc]
    apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans (one_le_section_successive P (by omega)))
    intro j _
    have he := h.successive_mono hv (i := i) (j := ⟨j.val,by omega⟩) (by change 0 ≤ j.val; omega)
    simpa only [hs, i, Fin.val_mk, Fin.val_castSucc] using he
  have hp := (minima_product (euclideanSection P) (euclideanSection_span P) hdim).2
  refine ⟨v i,hs ▸ subset_span (Set.mem_range_self i),hi,?_⟩
  have h0 := zero_le_one.trans (one_le_section_successive P (i := 0) (by omega))
  have hl := zero_le_one.trans (one_le_section_successive P (i := d) (by omega))
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hvb d) hl
  refine hb.trans ?_
  calc
    _ = (((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^d *
        (successive (euclideanSection P) 0 ^ d * successive (euclideanSection P) d) := by ring
    _ ≤ (((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^d *
        ((((d+1:ℕ):ℝ)*2^(d+1)*2^(d+1))^(d+1) * rationalHeight P) :=
      mul_le_mul_of_nonneg_left (hprod.trans hp) (by positivity)
    _ = _ := by simp only [mul_pow,← pow_mul]; ring

end Matrices
