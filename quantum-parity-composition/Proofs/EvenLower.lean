module

public import Proofs.EvenDecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower bounds near the center and at positive binomial tail. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Even
open Finset Code Barrier
open scoped Classical
variable {n q : ℕ} {ε η : ℝ}

theorem count (i : Fin n) (hn : n ≤ 2*q) :
    (Fintype.card ↥(middle i q):ℝ) = (1-2*tail n q) * Fintype.card ↥(half (Fin n)) := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  have hh : (2:ℝ) * #(half (Fin n)) = 2^n := by
    exact_mod_cast (show 2 * #(half (Fin n)) = 2^n by simpa using half_size (A:=Fin n))
  have hs : (2:ℝ) * #(high (Fin n) q) + 2 * #(middle i q) = 2^n := by
    exact_mod_cast (show 2 * #(high (Fin n) q) + 2 * #(middle i q) = 2^n by
      simpa using middle_size i (by simpa using hn : Fintype.card (Fin n) ≤ 2*q))
  rw [Fintype.card_coe,Fintype.card_coe]
  change _ = (1-2*((#(high (Fin n) q):ℝ)/2^n))*_
  field_simp
  rw [←hh] at *
  linarith [congrArg (fun y : ℝ => y * #(half (Fin n))) hs]

theorem fixed {ε₀ : ℝ} (hn : 2 ≤ n) (hr : n ≤ 2*q) (he : 0 ≤ ε) (he' : ε ≤ ε₀)
    (hη : 0 < η) (hη' : η ≤ 1/4) (hgap : 10*ε₀ + 6*η < 1)
    (ht : 1 - 2*tail n q ≤ η^2/2) :
    ∃ f : Cube (Fin n) → Bool,q < Q f ε := by
  let i : Fin n := ⟨0,by omega⟩
  let _ : Nonempty (Fin n) := ⟨i⟩
  have hs : 2 * #(half (Fin n)) = 2^n := by simpa using half_size (A:=Fin n)
  have hc : Fintype.card ↥(half (Fin n)) = 2*2^(n-2) := by
    rw [Fintype.card_coe]
    have h : 2^n = 2^(n-2)*4 := by
      calc 2^n = 2^(n-2+2) := by rw [Nat.sub_add_cancel hn]
           _ = _ := by rw [pow_add];norm_num
    omega
  obtain ⟨S,hS,hu⟩ := (tight i q).half hc hη hη' (by
    rw [count i hr]; exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  refine ⟨fun x => decide (x ∈ lift S),?_⟩
  by_contra! h
  have hv := obstruction i (q:=q) (by simpa using hr) (hu:=hu) (by linarith) (by linarith)
    ((decision_at he).mpr h)
  rw [Fintype.card_fin] at hv
  have eq : (2:ℝ)^n = 4 * #S := by
    rw [Fintype.card_coe] at hc
    exact_mod_cast (show 2^n = 4 * #S by omega)
  rw [eq] at hv
  have h₀ : (0:ℝ) < #S := by rw [hS];positivity
  have hu' : 10*ε+4*η+8*η*ε < 1 := by
    nlinarith [mul_lt_mul_of_pos_left (show ε < 1/10 by linarith) hη]
  nlinarith only [mul_lt_mul_of_pos_right hu' h₀,hv]

theorem varying (hn : 0 < n) (hr : n ≤ 2*q) (he : 0 ≤ ε) (ht : 0 < tail n q)
    (hgap : 64*ε < tail n q ^ 3) : ∃ f : Cube (Fin n) → Bool,q < Q f ε := by
  let i : Fin n := ⟨0,hn⟩
  let _ : Nonempty (Fin n) := ⟨i⟩
  have hw := count i hr
  have ht' : tail n q ≤ 1/2 := by
    have hc : (0:ℝ) < Fintype.card ↥(half (Fin n)) := by positivity
    have hm := Nat.cast_nonneg (α:=ℝ) (Fintype.card ↥(middle i q))
    rw [hw] at hm
    linarith [nonneg_of_mul_nonneg_left hm hc]
  obtain ⟨S,hS,hu⟩ := (tight i q).small ht ht' hw
  refine ⟨fun x => decide (x ∈ lift S),?_⟩
  by_contra! h
  have hv := obstruction i (q:=q) (by simpa using hr) (hu:=hu) (by linarith) (by linarith)
    ((decision_at he).mpr h)
  rw [Fintype.card_fin] at hv
  have eq : (2:ℝ)^n = 2*Fintype.card ↥(half (Fin n)) := by
    exact_mod_cast (show 2^n = 2*Fintype.card ↥(half (Fin n)) by
      simpa using (half_size (A:=Fin n)).symm)
  rw [eq] at hv
  have hc : (0:ℝ) < Fintype.card ↥(half (Fin n)) := by positivity
  have hm := mul_nonneg (by linarith : 0 ≤ 2-tail n q) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) #S) he)
  linarith only [hv,hm,mul_le_mul_of_nonneg_left hS ht.le,
    mul_lt_mul_of_pos_right hgap hc,mul_nonneg ht.le (mul_nonneg hc.le he)]

end ParityComposition.Even
