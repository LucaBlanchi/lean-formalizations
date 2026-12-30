module

public import Proofs.Persistent.Grid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the scale for each sufficiently large shell and obtain
the positive lower constant for fixed excess. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset Filter
open scoped Classical

variable {k b d w L r A N B T : ℕ} {η : ℝ}

lemma choose_grid (p : 0 < B) (a : 0 < d) (k T : ℕ)
    (u : (T+40*B+100*d)*B ≤ N) :
    ∃ w r L : ℕ, T ≤ w ∧ 20*(d*L+r) ≤ w ∧ w*B+r = N+k ∧ N ≤ L*(400*d*B) := by
  let w := (N+k)/B
  let r := (N+k)%B
  let L := w/(100*d)
  have f : T+40*B+100*d ≤ w := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have e : w*B+r = N+k := by
    rw [mul_comm];exact Nat.div_add_mod _ _
  have g : r < B := Nat.mod_lt _ p
  have t : 100*(d*L) ≤ w := by rw [←mul_assoc];exact Nat.mul_div_le _ _
  refine ⟨w,r,L,by omega,by omega,e,?_⟩
  have h : 0 < L := (Nat.le_div_iff_mul_le (by positivity : 0 < 100*d)).mpr
    (by change 1*(100*d) ≤ w;omega)
  have m : w ≤ L*(200*d) := by
    have := Nat.mod_lt w (by positivity : 0 < 100*d)
    have z : w%(100*d)+(100*d)*L = w := Nat.mod_add_div _ _
    have := Nat.le_mul_of_pos_right (100*d) h
    rw [show L*(200*d)=2*(100*d*L) by ring]
    omega
  have y : N ≤ (2*w)*B := by
    have := Nat.le_mul_of_pos_left B (by omega : 0 < w)
    rw [mul_assoc]
    omega
  exact y.trans ((Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 m)).trans (by apply le_of_eq;ring))

lemma positive_share (p : 0 < B) (h : N ≤ L*B) (d : ℕ) :
    (1/(B:ℝ))^d * (N:ℝ)^d ≤ ((L^d:ℕ):ℝ) := by
  rw [←mul_pow,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  exact_mod_cast h

lemma density (a : 100 ≤ A) (save : 100 ≤ η*A) (l : cost A ≤ k) (g : b ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      C*(N:ℝ)^(4*k+b-1) ≤ S.card ∧ ∀ n ∈ S, Good η (1/(cost A:ℝ)) N (4*k+b) n := by
  have kp : 0 < k := by have := (cost_lo A).trans l;omega
  let d := 4*k+b
  let B := mass A k b
  have p : 0 < B := mass_pos kp A b
  have t : 0 < d := by unfold d;omega
  refine ⟨(1/((400*d*B:ℕ):ℝ))^(d-1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((reserve k+40*B+100*d)*B)] with N hN
  obtain ⟨w,r,L,m,h,e,q⟩ := choose_grid p t k (reserve k) hN
  obtain ⟨S,sz,v⟩ := count_grid g l a save m h e
  exact ⟨S,by rw [sz];exact positive_share (by positivity) q _,v⟩

theorem persistent (p : 0 < η) (_u : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
      C*(N:ℝ)^(d-1) ≤ S.card ∧ ∀ n ∈ S, Good η c N d n := by
  obtain ⟨A,hA⟩ := exists_nat_gt (100+100/η)
  have t : (0:ℝ) < 100/η := by positivity
  have a : 100 ≤ A := by exact_mod_cast (show (100:ℝ) ≤ A by linarith)
  have save : 100 ≤ η*A := by
    rw [mul_comm]
    exact (div_le_iff₀ p).mp (by linarith)
  have := cost_lo A
  refine ⟨1/(cost A:ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*cost A)] with d h
  have f := density (k:=d/4) (b:=d%4) a save (by omega) (by omega)
  rw [show 4*(d/4)+d%4=d by omega] at f
  exact f

end ChainLengths.Gains
