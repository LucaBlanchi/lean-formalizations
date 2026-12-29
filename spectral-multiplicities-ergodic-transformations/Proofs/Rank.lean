module

public import Proofs.Fibres
public import Proofs.Orbits

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Module Finset

variable {m r : ℕ} [NeZero m] [NeZero r]
variable {H : Type} [AddCommGroup H] [Module ℂ H]
namespace Fibre
variable (F : Fibre m r H)

/-- Projection retaining the designated characters. -/
def projection (s : Finset (ZMod r)) := ∑ j ∈ s, F.P j

lemma idempotent (s : Finset (ZMod r)) : IsIdempotentElem (F.projection s) := by
  change F.projection s * F.projection s = F.projection s
  rw [projection, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  ext x
  change (∑ i ∈ s, F.P i) (F.P j x) = _
  rw [LinearMap.sum_apply]
  simp_rw [F.project]
  simp [hj]


lemma trace_constant (j : ZMod r) :
    LinearMap.trace ℂ H (F.P j) = LinearMap.trace ℂ H (F.P 0) := by
  have he (k : ZMod r) : F.T.conj (F.P k) = F.P (k+1) := by
    ext x
    obtain ⟨y, rfl⟩ := F.T.surjective x
    rw [F.shiftP, add_sub_cancel_right]
    change F.T (F.P k (F.T.symm (F.T y))) = _
    rw [F.T.symm_apply_apply]
  have h (n : ℕ) : LinearMap.trace ℂ H (F.P n) = LinearMap.trace ℂ H (F.P 0) := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, ← he, LinearMap.trace_conj', ih]
  simpa only [ZMod.natCast_zmod_val] using h j.val

lemma trace_selected (s : Finset (ZMod r)) :
    LinearMap.trace ℂ H (F.projection s) =
      (s.card : ℂ) * LinearMap.trace ℂ H (F.P 0) := by
  rw [projection, map_sum]
  simp_rw [F.trace_constant]
  rw [sum_const, nsmul_eq_mul]

variable [FiniteDimensional ℂ H]

lemma rank_selected (s : Finset (ZMod r)) :
    finrank ℂ (LinearMap.range (F.projection s)) =
      finrank ℂ H / r * s.card := by
  let k := finrank ℂ (LinearMap.range (F.projection {0}))
  have ht : LinearMap.trace ℂ H (F.P 0) = (k : ℂ) := by
    have he := (LinearMap.IsIdempotentElem.isProj_range _ (F.idempotent {0})).trace
    rw [F.trace_selected, card_singleton, Nat.cast_one, one_mul] at he
    exact he
  have hall := F.trace_selected univ
  rw [projection, F.complete, LinearMap.trace_one, card_univ, ZMod.card, ht, mul_comm] at hall
  have hdim : finrank ℂ H = k * r := by exact_mod_cast hall
  rw [hdim, Nat.mul_div_cancel _ (NeZero.pos _)]
  have he := (LinearMap.IsIdempotentElem.isProj_range _ (F.idempotent s)).trace
  rw [F.trace_selected, ht, mul_comm] at he
  exact_mod_cast he.symm

/-- At the generic upper bound the entire dimension and every retained
dimension are forced. -/
lemma rank_formula [Nontrivial H] (hu : finrank ℂ H ≤ m.lcm r) :
    finrank ℂ H = m.lcm r ∧ ∀ s : Finset (ZMod r),
      finrank ℂ (LinearMap.range (F.projection s)) = m.lcm r / r * s.card := by
  have h := le_antisymm hu F.lower
  exact ⟨h, fun s => (F.rank_selected s).trans (by rw [h])⟩

end Fibre

/-- Retained labels in an orbit parametrized from b. -/
def labels {B : Type} [AddCommGroup B] (v : B ≃+ B) (D : AddSubgroup B)
    (b : B) (r : ℕ) [NeZero r] : Finset (ZMod r) :=
  Finset.univ.filter fun k => v^[k.val] b ∈ D

lemma labels_card {B : Type} [AddCommGroup B] (v : B ≃+ B) (D : AddSubgroup B)
    (b : B) (r : ℕ) [NeZero r] :
    (labels v D b r).card = ((Finset.range r).filter (fun n => v^[n] b ∈ D)).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt i), (mem_filter.mp hi).2⟩
  · intro a _ b _ he
    exact ZMod.val_injective r he
  · intro n hn
    obtain ⟨hl, hm⟩ := mem_filter.mp hn
    have hv : (n : ZMod r).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hl)]
    exact ⟨n, mem_filter.mpr ⟨mem_univ _, by rw [hv]; exact hm⟩, hv⟩

end SpectralMultiplicity
