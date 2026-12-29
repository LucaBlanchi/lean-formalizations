module

public import Proofs.Blocks
public import Mathlib.Basic.Countable.Basic

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical

variable {m : ℕ} [NeZero m]

def direct (m : ℕ) [NeZero m] : AddSubgroup ((i : ℕ) → Block m i) where
  carrier := {x | ∃ n : ℕ, ∀ i ≥ n, x i = 0}
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨k, hk⟩
    exact ⟨max n k, fun i hi => by rw [Pi.add_apply, hn i ((le_max_left _ _).trans hi),
      hk i ((le_max_right _ _).trans hi), zero_add]⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, fun i hi => by rw [Pi.neg_apply, hn i hi, neg_zero]⟩

abbrev B (m : ℕ) [NeZero m] := ↥(direct m)

lemma cutoff (x : B m) : ∃ n : ℕ, ∀ i ≥ n, x.val i = 0 := x.property

instance countableB (m : ℕ) [NeZero m] : Countable (B m) := by
  let F (k : ℕ) (x : (j : Fin k) → Block m j.val) (i : ℕ) : Block m i :=
    if h : i < k then x ⟨i, h⟩ else 0
  have hc : (⋃ k, Set.range (F k)).Countable :=
    Set.countable_iUnion fun k => Set.countable_range (F k)
  apply Set.Countable.to_subtype
  apply hc.mono
  rintro x ⟨k, hk⟩
  refine Set.mem_iUnion.mpr ⟨k, fun j => x j.val, ?_⟩
  funext i
  by_cases hi : i < k
  · exact dite_eq_left hi
  · exact (dite_eq_right hi).trans (hk i (le_of_not_gt hi)).symm

lemma torsionB (x : B m) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨k, hk⟩ := cutoff x
  let P := ∏ i ∈ Finset.range k, prime m i
  have hP : 0 < P := Finset.prod_pos fun i _ => (prime_spec m i).1.pos
  refine ⟨P, hP, Subtype.ext ?_⟩
  funext i j
  change (P • x.val) i j = 0
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
  by_cases hi : i < k
  · have hd : prime m i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    rw [(ZMod.natCast_eq_zero_iff P _).mpr hd, zero_mul]
  · rw [hk i (le_of_not_gt hi), Pi.zero_apply, mul_zero]

def V (m : ℕ) [NeZero m] : B m ≃+ B m where
  toFun x := ⟨fun i => shift m i (x.val i), by
    obtain ⟨k, hk⟩ := cutoff x
    exact ⟨k, fun i hi => by dsimp only; rw [hk i hi, map_zero]⟩⟩
  invFun x := ⟨fun i => (shift m i).symm (x.val i), by
    obtain ⟨k, hk⟩ := cutoff x
    exact ⟨k, fun i hi => by dsimp only; rw [hk i hi, map_zero]⟩⟩
  left_inv x := Subtype.ext (funext fun i => (shift m i).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun i => (shift m i).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun i => map_add (shift m i) _ _)

lemma V_iter (x : B m) (n i : ℕ) :
    ((V m)^[n] x).val i = (shift m i)^[n] (x.val i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (shift m i) ih

lemma V_iter_zero (x : B m) (n i : ℕ) (hi : x.val i = 0) :
    ((V m)^[n] x).val i = 0 := by
  rw [V_iter, hi]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma V_periodic (x : B m) : 0 < Function.minimalPeriod (V m) x := by
  obtain ⟨k, hk⟩ := cutoff x
  apply Function.IsPeriodicPt.minimalPeriod_pos (Nat.pos_of_ne_zero (NeZero.ne (width m k)))
  apply Subtype.ext
  funext i
  by_cases hi : i < k
  · rw [V_iter, shift_returns _ _ _ (width_dvd m hi)]
  · exact (V_iter_zero x _ _ (hk i (le_of_not_gt hi))).trans (hk i (le_of_not_gt hi)).symm

def D (m : ℕ) [NeZero m] (E : Set ℕ) : AddSubgroup (B m) where
  carrier := {x | ∀ i, Line (x.val i) ∧ (i+1 ∉ E → x.val i = 0)}
  zero_mem' := fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' := by
    intro x y hx hy i
    change Line (x.val i + y.val i) ∧ (i+1 ∉ _ → x.val i + y.val i = 0)
    constructor
    · intro j hj
      rw [Pi.add_apply, (hx i).1 _ hj, (hy i).1 _ hj, zero_add]
    · intro he
      rw [(hx i).2 he, (hy i).2 he, zero_add]
  neg_mem' := by
    intro x hx i
    change Line (-x.val i) ∧ (i+1 ∉ _ → -x.val i = 0)
    constructor
    · intro j hj
      rw [Pi.neg_apply, (hx i).1 _ hj, neg_zero]
    · intro he
      rw [(hx i).2 he, neg_zero]

lemma D_mono (m : ℕ) [NeZero m] : Monotone (D m) :=
  fun _ _ h _ hx i => ⟨(hx i).1, fun he => (hx i).2 (fun h' => he (h h'))⟩

end SpectralMultiplicity
