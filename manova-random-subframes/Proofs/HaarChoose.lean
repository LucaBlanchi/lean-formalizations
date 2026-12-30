module

public import Proofs.HaarCount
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

open Real

theorem exp_small (ha : 0 < a) (hb : 0 < b) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^2*exp (-a*n) + exp (-b*n)/exp (-(b/2)*n) < 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha).add
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (b/2) (half_pos hb))
  simp only [rpow_two,rpow_zero,one_mul,zero_add] at ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (ht.eventually (gt_mem_nhds zero_lt_one))] with n hn
  rw [←exp_sub,show -b*(n:ℝ) - -(b/2)*n = -(b/2)*n by ring]
  exact hn

variable {m n k : ℕ} {ε : ℝ}

def Good (A : Finset (Fin n) → Submodule ℝ E) (B : Submodule ℝ E)
    (γ ε a b c : ℝ) (k : ℕ) (T : Rot E) :=
  (∀ i j : Fin n, T ∉ outside (A {i,j}) B (γ-ε) (γ+ε)) ∧
  ave (fun S => weight (outside (A S) B a b) T) k ≤ exp (-c*n)

theorem choose (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (h : PairRapid γ p a b) :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (A : Finset (Fin n) → Submodule ℝ V) (B : Submodule ℝ V) (k : ℕ), finrank ℝ V=n →
      (∀ S, finrank ℝ (A S) ≤ S.card) → k ≤ n → (k:ℝ) ≤ (p+η)*n →
      |(finrank ℝ B:ℝ)-γ*n| ≤ η*n → ∃ T, Good A B γ ε a b c k T := by
  obtain ⟨d,c,hd,hc,hl⟩ := h
  refine ⟨c/2,half_pos hc,?_⟩
  intro ε hε
  obtain ⟨e,f,he,hf,hr⟩ := pairRapid
    (rapid_zero (sub_pos.mpr hγ.2) (show 1-γ < 1-(γ-ε) by linarith))
    (rapid_zero hγ.1 (show γ < γ+ε by linarith))
  refine ⟨min d e,lt_min hd he,?_⟩
  filter_upwards [hl,hr,exp_small hf hc,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/e))] with n hl' hu' hx hn
  intro V _ _ _ A B k hn₀ ha hk hk' hb
  have hd' := mul_le_mul_of_nonneg_right (min_le_left d e) (Nat.cast_nonneg n)
  have he' := mul_le_mul_of_nonneg_right (min_le_right d e) (Nat.cast_nonneg n)
  let S := fun ij : Fin n × Fin n => outside (A {ij.1,ij.2}) B (γ-ε) (γ+ε)
  let D := fun I => outside (A I) B a b
  have hs (ij : Fin n × Fin n) (_ : ij ∈ univ) : mass (S ij) ≤ exp (-f*n) := by
    refine hu' _ _ hn₀ ?_ (hb.trans he')
    have hh : finrank ℝ (A {ij.1,ij.2}) ≤ 2 :=
      (ha _).trans ((card_insert_le ..).trans (by simp))
    exact le_trans (by exact_mod_cast hh : (finrank ℝ (A {ij.1,ij.2}):ℝ) ≤ 2)
      (by linarith [(div_le_iff₀ he).mp hn])
  have hd'' (I : Finset (Fin n)) (hi : I ∈ layer (Fin n) k) : mass (D I) ≤ exp (-c*n) := by
    refine hl' _ _ hn₀ ?_ (hb.trans hd')
    have hh : (finrank ℝ (A I):ℝ) ≤ k := by exact_mod_cast (ha _).trans_eq ((mem_layer I).mp hi)
    linarith only [hh,hk',hd']
  obtain ⟨T,ht,ht'⟩ := select S D univ (layer (Fin n) k)
    (fun _ => outside_meas ..) (fun _ => outside_meas ..) hs hd''
    (layer_pos (by simpa)) (exp_pos (-(c/2)*n)) (by simpa [sq] using hx)
  exact ⟨T,fun i j => ht (i,j) (mem_univ _),ht'⟩


end Haar

end ManovaMoments
