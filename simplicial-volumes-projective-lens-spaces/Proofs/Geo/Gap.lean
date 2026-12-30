module

public import Proofs.Geo.LogLower

/-! Lower estimates from two simultaneous reductions of each p-adic chain. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma precision_cost {x : ℤ_[p]} (t : PadicInt.toZModPow (b+1) x ≠ 0) :
    ((p:ℝ)^b)⁻¹ ≤ ‖x‖ := by
  by_contra! h
  apply t
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow,
    Nat.cast_add,Nat.cast_one,neg_add,←sub_eq_add_neg,←PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one,
    zpow_neg,zpow_natCast]
  exact h

lemma reduction_cost (z : Sc ℤ_[p] X n) (b : ℕ) :
    let a := ((p:ℝ)^b)⁻¹
    (1-a)*(coeff PadicInt.toZMod z).support.card +
      a * (coeff (PadicInt.toZModPow (b+1)) z).support.card ≤ size z := by
  intro a
  let s := (coeff PadicInt.toZMod z).support
  let t := (coeff (PadicInt.toZModPow (b+1)) z).support
  have split (S : Finset (Sing X n)) (e : S ⊆ z.support) (b : ℝ) :
      b * S.card = ∑ x ∈ z.support, if x ∈ S then b else 0 := by
    rw [←sum_filter,show z.support.filter (· ∈ S) = S from
      Subset.antisymm (fun _ q => (mem_filter.mp q).2)
        (fun _ q => mem_filter.mpr ⟨e q,q⟩),sum_const,nsmul_eq_mul,mul_comm]
  rw [split s (coeff_support _ _),split t (coeff_support _ _),←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have ha : 0 ≤ a := by unfold a;positivity
  by_cases q : x ∈ s
  · have u := (padic p).detects (z x) (Finsupp.mem_support_iff.mp q)
    rw [ite_eq_left q,PadicInt.isUnit_iff.mp u]
    split <;> linarith
  rw [ite_eq_right q,zero_add]
  split
  · rename_i h;exact precision_cost (b:=b) (Finsupp.mem_support_iff.mp h)
  exact norm_nonneg _

lemma reduction_volume (p : ℕ) [Fact p.Prime] (b r k : ℕ) [NeZero r] :
    let a := ((p:ℝ)^b)⁻¹
    (sv (ZMod p) r k : ℝ) + a * ((sv (ZMod (p^(b+1))) r k : ℝ) - sv (ZMod p) r k) ≤
      nv ℤ_[p] r k := by
  intro a
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have ha : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  apply le_nv
  intro c g
  apply le_trans _ (reduction_cost c b)
  rw [show (sv (ZMod p) r k : ℝ) + a * ((sv (ZMod (p^(b+1))) r k : ℝ) - sv (ZMod p) r k) =
    (1-a)*sv (ZMod p) r k + a*sv (ZMod (p^(b+1))) r k by ring]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sv_le (coeff_basis PadicInt.toZMod g)))
      (sub_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sv_le
      (coeff_basis (PadicInt.toZModPow (b+1)) g))) (by unfold a;positivity))

end CyclicBar.Geo
