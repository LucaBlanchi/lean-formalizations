module

public import Matrices.GraphIndex
public import Matrices.GraphTranslations
public import Matrices.Totient
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

variable {l k : ℕ} (a : Fin (l+1) → ℝ) (b : Fin (k+1) → ℝ) (Q : ℕ)

abbrev GraphFamily := Σ q : ↥(Finset.Icc 1 Q), GraphCode q.val l k × GraphTranslation a b

theorem graph_ne_zero (q : ↥(Finset.Icc 1 Q)) : NeZero q.val :=
  ⟨(show 0 < q.val from (Finset.mem_Icc.mp q.property).1).ne'⟩

attribute [local instance] graph_ne_zero

def graphMatrix (p : GraphFamily a b Q) : Matrix (Fin (l+1)) (Fin (k+1)) ℚ :=
  graphRational p.2.1 (graphTranslation a b p.2.2)

theorem graphMatrix_injective : Function.Injective (graphMatrix a b Q) := by
  rintro ⟨q,c,z⟩ ⟨r,d,w⟩ h
  change graphRational c (graphTranslation a b z) = graphRational d (graphTranslation a b w) at h
  have he : q = r := Subtype.ext (graphRational_eq_denominator _ _ h)
  subst r
  have hp := graphRational_injective (a₁ := (c,graphTranslation a b z))
    (a₂ := (d,graphTranslation a b w)) h
  have hc : c = d := congrArg Prod.fst hp
  have hz : z = w := graphTranslation_injective a b (congrArg Prod.snd hp)
  rw [hc,hz]

theorem graphFamily_weight :
    (∑ p : GraphFamily a b Q, 1 / (p.1.val : ℝ)^(l+k+2)) =
      (Fintype.card (GraphTranslation a b) : ℝ) *
      ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ) / (q : ℝ)^2 := by
  rw [Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 Q)]
  apply Finset.sum_congr rfl
  intro q _
  have hn : (q.val : ℝ) ≠ 0 := by exact_mod_cast (graph_ne_zero Q q).out
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, graphCode_card]
  push_cast
  simp only [pow_add]
  field_simp

theorem graphFamily_log_lower (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {H : ℝ} (h : (∏ i, a i) * (∏ j, b j) = H⁻¹) :
    (∏ j, b j)^(l+1+(k+1)) * H^(k+1) * (Real.log (Q+1) / 2) ≤
      ∑ p : GraphFamily a b Q, 1 / (p.1.val : ℝ)^(l+k+2) := by
  have hl := log_add_one_le_harmonic Q
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
    Nat.cast_one] at hl
  simp only [← one_div] at hl
  rw [graphFamily_weight]
  exact mul_le_mul (graphTranslation_compensation a b ha hb h)
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (hl.trans (harmonic_le_totient_weight Q)))
    (div_nonneg (Real.log_nonneg (by simp)) (by norm_num)) (Nat.cast_nonneg _)

instance graphFamilyFintype : Fintype (GraphFamily a b Q) := by
  unfold GraphFamily
  infer_instance

end
end Matrices
