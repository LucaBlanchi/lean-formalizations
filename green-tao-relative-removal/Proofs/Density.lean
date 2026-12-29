module
public import Proofs.PrimeAP
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Combinatorics.Pigeonhole
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]

open Real

theorem cheby : ∀ᶠ n : ℕ in atTop, log 2 / 2 * n ≤ (n.primeCounting:ℝ) * log n := by
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (isLittleO_log_id_atTop.def (by positivity : 0 < log 2 / 4)),
    eventually_ge_atTop 1] with n hn h
  have l : (1:ℝ) ≤ n := by exact_mod_cast h
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] at hn
  refine le_trans ?_ ((Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n))
  nlinarith [(le_abs_self _).trans hn]

theorem root {d y : ℕ} (p : 0 < d) (e : 1 < y) :
    ∃ R : ℕ, y ≤ R^d ∧ R^d ≤ 2^d*y := by
  have z : ∃ r : ℕ, y ≤ r^d := ⟨y,Nat.le_self_pow p.ne' _⟩
  let R := Nat.find z
  have h : y ≤ R^d := Nat.find_spec z
  have l : 1 < R := by
    by_contra! n
    have := h.trans (Nat.pow_le_pow_left n d)
    simp at this
    omega
  have u := lt_of_not_ge (Nat.find_min z (show R-1 < R by omega))
  refine ⟨R,h,?_⟩
  calc
    _ ≤ (2*(R-1))^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ u.le

variable {B : Set ℕ} [DecidablePred (· ∈ B)]
def count (B : Set ℕ) [DecidablePred (· ∈ B)] (y : ℕ) := ((Icc 1 y).filter (· ∈ B)).card
def band (B : Set ℕ) [DecidablePred (· ∈ B)] (R d : ℕ) :=
  (Icc (R+1) (R^d)).filter (· ∈ B)

theorem thin (d : ℕ) (u : 0 < d)
    (b : 0 < limsup (fun y : ℕ => (count B y:ℝ) / y.primeCounting) atTop) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ R : ℕ in atTop, c * (R:ℝ)^d ≤ (count B (R^d):ℝ)*log R := by
  obtain ⟨δ,p,h⟩ := exists_between b
  have q : ∃ᶠ y : ℕ in atTop, δ < (count B y:ℝ)/y.primeCounting := by
    apply frequently_lt_of_lt_limsup _ h
    exact isCoboundedUnder_le_of_le _ (x:=(0:ℝ)) (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have po := log_pos (by norm_num : (1:ℝ) < 2)
  let c := δ * (log 2 / 2) / ((2:ℝ)^d * d)
  have pd : 0 < (d:ℝ) := by positivity
  refine ⟨c,by unfold c; positivity,frequently_atTop.mpr ?_⟩
  intro K
  obtain ⟨y,e,w,hk,hy⟩ := (q.and_eventually (cheby.and
    ((eventually_gt_atTop (K^d)).and (eventually_gt_atTop 1)))).exists
  obtain ⟨R,g,l⟩ := root u hy
  have t : K ≤ R := le_of_not_gt fun f => hk.not_ge (g.trans (Nat.pow_le_pow_left f.le d))
  refine ⟨R,t,?_⟩
  have pn : (0:ℝ) < y.primeCounting := by
    by_contra! a
    rw [le_antisymm a (by positivity),div_zero] at e
    linarith
  have r : 0 < y := by omega
  have v := Real.log_le_log (by positivity : (0:ℝ) < y) (show (y:ℝ) ≤ (R:ℝ)^d by exact_mod_cast g)
  rw [Real.log_pow] at v
  have m : (count B y:ℝ) ≤ count B (R^d) := by
    exact_mod_cast card_le_card (filter_subset_filter (· ∈ B) (Icc_subset_Icc le_rfl g))
  have a : (R:ℝ)^d ≤ 2^d * y := by exact_mod_cast l
  have f := (lt_div_iff₀ pn).mp e
  apply le_of_mul_le_mul_left _ pd
  calc
    _ = δ * (log 2 / 2) * ((R:ℝ)^d / 2^d) := by unfold c; field_simp
    _ ≤ δ * (log 2 / 2) * y :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ ((2:ℝ)^d)])) (by positivity)
    _ ≤ δ * ((y.primeCounting:ℝ) * log y) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w p.le
    _ ≤ (count B (R^d):ℝ) * ((d:ℝ)*log R) := by
      rw [← mul_assoc]
      exact mul_le_mul (f.le.trans m) v (log_natCast_nonneg _) (by positivity)
    _ = _ := by ring

end SimplexRemoval.Sieve
