module

public import Proofs.HaarOutside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

variable {ι J : Type} {S : ι → Set (Rot E)}

def count (S : ι → Set (Rot E)) (I : Finset ι) (T : Rot E) := ∑ i ∈ I, weight (S i) T

theorem count_pos (S : ι → Set (Rot E)) (I : Finset ι) (T : Rot E) :
    0 ≤ count S I T := sum_nonneg fun _ _ => weight_nonneg ..

theorem count_int (hS : ∀ i, MeasurableSet (S i)) (I : Finset ι) :
    Integrable (count S I) (law E) :=
  integrable_finsetSum _ fun i _ => integrable_weight _ (hS i)

theorem count_bound (hS : ∀ i, MeasurableSet (S i)) {I : Finset ι}
    (hm : ∀ i ∈ I, mass (S i) ≤ a) :
    (∫ T, count S I T ∂law E) ≤ I.card*a := by
  unfold count
  rw [integral_finsetSum _ (fun i _ => integrable_weight _ (hS i))]
  simpa [mass] using sum_le_sum hm

theorem select (S : ι → Set (Rot E)) (D : J → Set (Rot E)) (I : Finset ι) (K : Finset J)
    (hS : ∀ i, MeasurableSet (S i)) (hD : ∀ j, MeasurableSet (D j))
    (hm : ∀ i ∈ I, mass (S i) ≤ a) (hn : ∀ j ∈ K, mass (D j) ≤ b)
    (hk : (0:ℝ) < K.card) (ht : 0 < t) (h : I.card*a+b/t < 1) :
    ∃ T, (∀ i ∈ I, T ∉ S i) ∧ count D K T/K.card ≤ t := by
  have hw (T) : 0 ≤ count D K T/K.card/t := by
    exact div_nonneg (div_nonneg (count_pos ..) hk.le) ht.le
  have he : (∫ T, count S I T+count D K T/K.card/t ∂law E) < 1 := by
    rw [integral_add (count_int hS I) (((count_int hD K).div_const _).div_const _),
      integral_div,integral_div]
    refine lt_of_le_of_lt (add_le_add (count_bound hS hm) (div_le_div_of_nonneg_right ?_ ht.le)) h
    rw [div_le_iff₀' hk]
    exact count_bound hD hn
  obtain ⟨T,hT⟩ : ∃ T, count S I T+count D K T/K.card/t < 1 := by
    by_contra! hh
    have hu := integral_mono (integrable_const 1)
      ((count_int hS I).add (((count_int hD K).div_const _).div_const _)) hh
    simp only [integral_const,probReal_univ,one_smul] at hu
    exact he.not_ge hu
  refine ⟨T,?_,(div_le_one ht).mp (by linarith only [hT,count_pos S I T])⟩
  intro i hi hmem
  have hh : weight (S i) T ≤ count S I T :=
    single_le_sum (f:=fun i => weight (S i) T) (fun _ _ => weight_nonneg ..) hi
  rw [weight,Set.indicator_of_mem hmem] at hh
  linarith only [hw T,hh,hT]


end Haar

end ManovaMoments
