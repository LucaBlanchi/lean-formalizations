module

public import Proofs.BinomialTilt
public import Proofs.Interrogation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniformity includes errors exponentially or superexponentially small in n. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Window
open Finset Code Real Filter Topology
open scoped Classical
variable {n q : ℕ} {ε ε₀ c η L : ℝ}

theorem large (hn : (256:ℝ) ≤ n) (hq : n ≤ 2*q) (hu : 8*(q:ℝ) ≤ 5*n)
    (hL : 1024 ≤ L) (he : exp (-L) = ε)
    (hc : 0 < c) (hc' : c ≤ 1/100) (hd : 2*(q:ℝ)-n ≤ 2*c*(√L+1)*√n) :
    64*ε < tail n q ^ 3 := by
  let d := 2*c*(√L+1)
  have hs : 32 ≤ √L := by nlinarith [sqrt_nonneg L,sq_sqrt (by linarith : 0 ≤ L)]
  have hh : d+4 ≤ √L/4 := by
    unfold d
    linarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ √L+1 by positivity)]
  have hh' := pow_le_pow_left₀ (by unfold d;positivity) hh 2
  have hp := tail_lower hn hq hu hd
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hp 3)
  rw [←he,←exp_nat_mul]
  have hx : 64 < exp 64 := by linarith [add_one_le_exp (64:ℝ)]
  apply (mul_lt_mul_of_pos_right hx (exp_pos (-L))).trans
  rw [←exp_add,exp_lt_exp]
  push_cast
  change _ < 3*(-32-(d+4)^2)
  nlinarith [sq_sqrt (by linarith : 0 ≤ L)]

theorem hard (hn : (256:ℝ) ≤ n) (he : 0 < ε) (he' : ε ≤ ε₀)
    (hη : 0 < η) (hη' : η ≤ 1/4) (hgap : 10*ε₀ + 6*η < 1)
    (hc : 0 < c) (hc' : c ≤ 1/100) (ht : 1024*exp 25*c ≤ η^2)
    (hnc : 1 ≤ c*√n) :
    ∃ f : Cube (Fin n) → Bool,
      (n:ℝ)/2+c*min (n:ℝ) (√(n*log (1/ε))) ≤ Q f ε := by
  let L := log (1/ε)
  have hL : 0 ≤ L := log_nonneg ((one_le_div he).mpr (by linarith))
  have ee : exp (-L) = ε := by unfold L;rw [exp_neg,exp_log (by positivity),one_div,inv_inv]
  let r := (n:ℝ)/2+c*min (n:ℝ) (√(n*L))
  let q := ⌈r⌉₊
  have hb : (n:ℝ)/2 ≤ r := le_add_of_nonneg_right (by positivity)
  have hq : r ≤ q := Nat.le_ceil _
  have hx : (q:ℝ) < r+1 := Nat.ceil_lt_add_one (by unfold r;positivity)
  have hu : 8*(q:ℝ) ≤ 5*n := by
    unfold r at hx
    linarith [mul_le_mul hc' (min_le_left (n:ℝ) (√(n*L))) (by positivity) (by norm_num)]
  have hh : n ≤ 2*q := by exact_mod_cast (show (n:ℝ) ≤ 2*q by linarith)
  have hd : 2*(q:ℝ)-n ≤ 2*c*(√L+1)*√n := by
    unfold r at hx
    rw [sqrt_mul (by positivity : 0 ≤ (n:ℝ))] at hx
    linarith [mul_le_mul_of_nonneg_left (min_le_right (n:ℝ) (√n*√L)) hc.le]
  have hk : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  suffices ∃ f : Cube (Fin n) → Bool,q < Q f ε by
    obtain ⟨f,hf⟩ := this
    exact ⟨f,hq.trans (Nat.cast_le.mpr hf.le)⟩
  rcases le_total 1024 L with h|h
  · exact Even.varying (by omega) hh he.le ((exp_pos _).trans_le (tail_lower hn hh hu hd))
      (large hn hh hu h ee hc hc' hd)
  apply Even.fixed hk hh he.le he' hη hη' hgap
  have hw : √L ≤ 32 := by nlinarith [sqrt_nonneg L,sq_sqrt hL]
  have hz : 2*(q:ℝ)-n+1 ≤ 67*c*√n := by
    linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ c*√n by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < √n from sqrt_pos.mpr (by linarith))
  have hm := center hn hh
  linarith only [hm,mul_le_mul_of_nonneg_right hz (exp_pos 25).le,
    mul_le_mul_of_nonneg_right ht (sqrt_nonneg (n:ℝ)),
    show 0 ≤ c*√n*exp 25 by positivity]

theorem easy (n : ℕ) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε < 1/10) (f : Cube (Fin n) → Bool) :
    (Q f ε:ℝ) ≤ n/2 + 2*min (n:ℝ) (√(n*log (1/ε))) := by
  have h (q : ℕ) (hq : tail n q ≤ ε) : Q f ε ≤ q := by
    exact (decision_at he.le).mp (decision_iff.mpr
      ((decision_iff.mp (Readout.upper q f).decision).mono le_rfl hq))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total (n:ℝ) (√(n*log (1/ε))) with h₁|h₁
  · rw [min_eq_left h₁]
    have hz : tail n n = 0 := by
      have hh : ({s : Finset (Fin n) | n < #s} : Finset (Finset (Fin n))) = ∅ := by
        ext s;simp [show #s ≤ n by simpa using card_le_univ s]
      unfold tail;rw [hh];simp
    exact le_trans (Nat.cast_le.mpr (h n (hz.le.trans he.le))) (by linarith)
  rw [min_eq_right h₁]
  let L := log (1/ε)
  have hl : 1 ≤ L := by
    unfold L
    rw [←exp_le_exp,exp_log (by positivity),le_div_iff₀ he]
    nlinarith [exp_one_lt_three]
  let q := ⌈(n:ℝ)/2+√(n*L)⌉₊
  have hq := upper_at hn (by linarith : 0 ≤ L)
    (Nat.le_ceil ((n:ℝ)/2+√(n*L)))
  have ee : exp (-L) = ε := by unfold L;rw [exp_neg,exp_log (by positivity),one_div,inv_inv]
  have hh : (q:ℝ) < n/2 + √(n*L) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs : 1 ≤ √(n*L) := by simpa using sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hn' hl)
  exact le_trans (Nat.cast_le.mpr (h q (hq.trans_eq ee))) (by change _ ≤ n/2+2*√(n*L);linarith)

end ParityComposition.Window
