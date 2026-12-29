module

public import Proofs.Pump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two alternatives for the ordinary cost. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial

variable {p : ℤ[X]}

theorem Fast.poly (hp : p.Monic) (hq : PositiveCoeffs p) :
    Fast (fun x => (p.eval (x:ℤ)).toNat) := by
  let f (i x : ℕ) := (p.coeff i).toNat * x^i
  have aux (S : Finset ℕ) (hS : S ⊆ p.support) (hne : S.Nonempty) :
      Fast (fun x => ∑ i ∈ S, f i x) := by
    induction S using Finset.induction_on with
    | empty => simp at hne
    | @insert i S hi ih =>
      have l : p.coeff i ≠ 0 := mem_support_iff.mp (hS (Finset.mem_insert_self _ _))
      have hfi : Fast (f i) :=
        (Fast.const _ (by have := hq i; omega)).mul (Fast.id.pow i)
      simp_rw [Finset.sum_insert hi]
      rcases S.eq_empty_or_nonempty with h|h
      · simpa [h] using hfi
      exact hfi.add (ih ((Finset.subset_insert _ _).trans hS) h)
  have e (x : ℕ) : (p.eval (x:ℤ)).toNat = ∑ i ∈ p.support, f i x := by
    have e' : p.eval (x:ℤ) = ((∑ i ∈ p.support, f i x : ℕ) : ℤ) := by
      rw [eval_eq_sum,Polynomial.sum,Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold f; rw [Nat.cast_mul,Int.toNat_of_nonneg (hq i),Nat.cast_pow]
    rw [e',Int.toNat_natCast]
  simp_rw [e]
  exact aux _ (Finset.Subset.refl _) ⟨p.natDegree,mem_support_iff.mpr (by rw [hp.coeff_natDegree]; decide)⟩

theorem poly_lower (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∀ᶠ t : ℕ in atTop, t ≤ length (input p t) := by
  filter_upwards [poly_bounds hp hd,eventually_ge_atTop 2] with t hb ht
  have h := (Nat.le_self_pow hd.ne' _).trans hb.2.1
  have hn : 0 < input p t := by have := tower_big t; omega
  obtain ⟨a,ha,e⟩ := minimal hn
  by_contra! hno
  have hs : tower (t-1) < input p t := by
    have hm : 2 < tower (t-1) := tower_strict (show 0 < t-1 by omega)
    have he : tower t = tower (t-1)^2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t),tower_add]
      rfl
    nlinarith
  exact hs.not_ge ((e.ge.trans ((le_high le_rfl).trans (ha.size le_rfl))).trans
    (tower_mono (by omega)))

theorem poly_permanent (hp : p.Monic) (hd : 0 < p.natDegree)
    (hq : PositiveCoeffs p) :
    ∃ B : ℕ, ∀ᶠ t : ℕ in atTop, length (input p t) = t+B := by
  classical
  have ex : ∃ B : ℕ, ∃ᶠ t : ℕ in atTop, length (input p t) ≤ t+B := by
    obtain ⟨B,hB⟩ := (Fast.poly hp hq).bound
    exact ⟨B,(Eventually.of_forall hB).frequently⟩
  let B := Nat.find ex
  have bound := (pump hp hd B (Nat.find_spec ex)).2
  refine ⟨B,?_⟩
  by_cases hb : B = 0
  · filter_upwards [bound,poly_lower hp hd] with t ht he
    omega
  have hmin := not_frequently.mp (Nat.find_min ex (show B-1 < B by omega))
  filter_upwards [bound,hmin] with t ht he
  omega

theorem poly_diverges (hp : p.Monic) (hd : 0 < p.natDegree)
    (hq : ¬PositiveCoeffs p) (B : ℕ) :
    ∀ᶠ t : ℕ in atTop, t+B < length (input p t) := by
  have h := not_frequently.mp (mt (fun H => (pump hp hd B H).1) hq)
  exact h.mono fun _ hl => lt_of_not_ge hl

end AMC
