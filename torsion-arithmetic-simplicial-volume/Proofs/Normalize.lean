module

public import Proofs.Modular

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F X : Type*} {I : Type} [Fintype I] {p : ℕ} [hp : Fact p.Prime]
    {B : Matrix X F ℤ} {s : I → X} {w : X → ℤ}

theorem unit_norm {x : ℤ_[p]} (e : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  apply (PadicInt.norm_le_one x).eq_of_not_lt
  intro h
  apply e
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  exact (PadicInt.norm_lt_one_iff_dvd x).mp h

theorem normalize {y : I → ℤ} (h : Cycle B s y)
    (e : Fundamental B w s (fun i => (y i : ZMod p))) :
    (∃ x : I → ℚ, Fundamental B w s x) ∧ (∃ x : I → ℤ_[p], Fundamental B w s x) := by
  have v : ((∑ i, y i * w (s i) : ℤ) : ZMod p) = 1 := by
    push_cast; exact e.2
  have nz : (∑ i, y i * w (s i)) ≠ 0 := by
    intro g; rw [g,Int.cast_zero] at v; exact zero_ne_one v
  constructor
  · have c := h.map (Int.castRingHom ℚ)
    refine ⟨_,Fundamental.scale c ((↑(∑ i, y i * w (s i) : ℤ) : ℚ)⁻¹) ?_⟩
    simpa using inv_mul_cancel₀ (show ((↑(∑ i, y i * w (s i) : ℤ) : ℚ)) ≠ 0 by exact_mod_cast nz)
  · have c := h.map (Int.castRingHom ℤ_[p])
    have u : IsUnit ((∑ i, y i * w (s i) : ℤ) : ℤ_[p]) := by
      apply PadicInt.isUnit_iff.mpr
      exact unit_norm (by rw [map_intCast,v]; exact one_ne_zero)
    refine ⟨_,Fundamental.scale c (↑u.unit⁻¹) ?_⟩
    simp

theorem large_norm (x : ℚ_[p]) (e : 1 < ‖x‖) : (p:ℝ) ≤ ‖x‖ := by
  have t : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have nz : x ≠ 0 := by intro g; simp [g] at e; norm_num at e
  rw [Padic.norm_eq_zpow_neg_valuation nz] at e ⊢
  have j : (0:ℤ) < -x.valuation :=
    (zpow_lt_zpow_iff_right₀ t).mp (by simpa using e)
  simpa using (zpow_le_zpow_right₀ t.le (show (1:ℤ) ≤ -x.valuation by omega))

theorem small_norm (k : ℕ) (x : ℤ_[p]) (e : ‖x‖ < (p:ℝ)^(-(k:ℤ))) :
    PadicInt.toZModPow (k+1) x = 0 := by
  by_cases nz : x = 0
  · simp [nz]
  have t : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow,PadicInt.norm_eq_zpow_neg_valuation nz]
  rw [PadicInt.norm_eq_zpow_neg_valuation nz] at e
  have := (zpow_lt_zpow_iff_right₀ t).mp e
  exact zpow_le_zpow_right₀ t.le (by omega)

end BoundaryMinors
