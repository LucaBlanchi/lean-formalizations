module

public import Proofs.LogRate
public import Proofs.Scalar
import Mathlib.Tactic.Linarith

/-! The quantitative direction of Corollary 5.1. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC AMC.Cost Polynomial Filter Finset

lemma bounded_height {p : ℤ[X]} (hp : p.Monic) (hd : 0 < p.natDegree)
    (neg : ¬ PositiveCoeffs p) {B N : ℕ} (lo : 2*weight p + 4 ≤ N) :
    ∃ t ≥ N, t ≤ N + limit (2*B) ∧ t+2*B < length (input p t) := by
  obtain ⟨t,ht,c⟩ := quantitative_reject hp hd neg (2*B) (Icc N (N+limit (2*B)))
    (fun i hi => lo.trans (mem_Icc.mp hi).1) (by rw [Nat.card_Icc];omega)
  exact ⟨t,(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,c⟩

lemma power_witness {a : ℕ → ℕ} {m b : ℕ} (hb : 0 < b) (bad : b ∉ Generated a m) :
    ∀ᶠ B : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ n ≤ cap 4096 B ∧ joint a m n + B < length (n^b) := by
  let S := {i : ℕ | i ∈ Generated a m ∨ b < i}
  have hs : Numerical S := by
    refine ⟨.inl (AddSubmonoid.zero_mem _),?_,b+1,by omega,fun k hk => .inr hk⟩
    rintro u (hu|hu) v (hv|hv)
    · exact .inl ((Generated a m).add_mem hu hv)
    all_goals exact .inr (by omega)
  obtain ⟨W,hw,_,_,dp,hp⟩ := monic_semigroup hs
  have good (i : ℕ) (hi : i < m) : Pos (W^a i) := by
    change a i ∈ expSet W
    rw [hp]
    exact .inl (AddSubmonoid.subset_closure ⟨i,hi,rfl⟩)
  have neg : ¬ PositiveCoeffs (W^b) := by
    change b ∉ expSet W
    rw [hp]
    exact fun h => h.elim bad (lt_irrefl _)
  obtain ⟨K,hK⟩ := uniform_budget id (range m)
    (fun j t => (W^a j).eval (tower t:ℤ)) (fun j hj => eval_pos_mem id (good _ (mem_range.mp hj)))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (grow hw dp 1)
  let N := L+2*weight (W^b)+4
  filter_upwards [eventually_ge_atTop (N+W.natDegree+m*K+2)] with B hB
  have big : 2 ≤ B := by omega
  obtain ⟨t,ht,u,ht'⟩ := bounded_height (hw.pow b)
    (by rw [natDegree_pow]; exact Nat.mul_pos hb dp) neg (B:=B)
    (by unfold N;omega : 2*weight (W^b)+4 ≤ N)
  obtain ⟨eq,lo,hi⟩ := hL t (by unfold N at ht;omega)
  rw [pow_one,mul_one] at hi
  have cost : Builds (fun j => input W t ^ a j) m (1+t+m*K) := by
    apply build_budget (fun _ _ => Nat.pow_pos (by omega : 0 < input W t))
    intro i hi
    rw [Nat.cast_pow,eq,←eval_pow]
    exact hK t i (mem_range.mpr hi)
  have le : joint a m (input W t) ≤ 1+t+m*K := cost.le
  rw [input_power W eq] at ht'
  exact ⟨input W t,by omega,hi.trans (tower_mono ((by omega :
    t+(W.natDegree+1)+1 ≤ limit (2*B)+B).trans (room big))),by omega⟩

lemma rate_of_witness {A B : ℕ → ℕ} (w : ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
    0 < n ∧ n ≤ cap 4096 k ∧ A n + k < B n) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ x ∧
      (A n:ℝ) + (log3 x / Real.logb 2 (log3 x)) / 16384 ≤ B n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp w
  filter_upwards [eventually_ge_atTop (cap 4096 (N+2):ℝ)] with x hx
  obtain ⟨k,hk,le,lt⟩ := next_cap (by decide : 0 < 4096) (by omega : 2 ≤ N+2) x hx
  obtain ⟨n,hn,ns,c⟩ := hN k (by omega)
  have r := (rate_window (by decide : 0 < 4096) (by omega : 2 ≤ k) le lt).2
  refine ⟨n,hn,(by exact_mod_cast ns : (n:ℝ) ≤ ↑(cap 4096 k)).trans le,?_⟩
  have cc : (A n:ℝ)+k < B n := by exact_mod_cast c
  norm_num at r
  linarith

end PolyPowers
