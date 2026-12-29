module

public import Proofs.Eigenvectors
public import Mathlib.LinearAlgebra.Trace

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Module Finset

variable {m r : ℕ} [NeZero m] [NeZero r]
variable {H : Type} [AddCommGroup H] [Module ℂ H]

/-- Fibrewise relations for one character orbit of length r. L is the
lattice action, T shifts its coordinates and the character projections P.
The spectral hypothesis on lattice differences appears as 'free'. -/
structure Fibre (m r : ℕ) [NeZero m] [NeZero r] (H : Type)
    [AddCommGroup H] [Module ℂ H] where
  T : H ≃ₗ[ℂ] H
  L : ZMod m → End ℂ H
  P : ZMod r → End ℂ H
  commute : ∀ i j x, L i (L j x) = L j (L i x)
  preserves : ∀ i j x, L i (P j x) = P j (L i x)
  shiftL : ∀ i x, L i (T x) = T (L (i-1) x)
  shiftP : ∀ j x, P j (T x) = T (P (j-1) x)
  free : ∀ i, i ≠ 0 → ∀ x, x ≠ 0 → L 0 x ≠ L i x
  complete : ∑ j, P j = 1
  project : ∀ i j x, P i (P j x) = if i = j then P j x else 0

namespace Fibre
variable (F : Fibre m r H)

lemma shift_many {s : ℕ} (p : ZMod s → End ℂ H)
    (hp : ∀ j x, p j (F.T x) = F.T (p (j-1) x))
    (i : ZMod s) (n : ℕ) (x : H) :
    p i (F.T^[n] x) = F.T^[n] (p (i-n) x) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hp, ih, Function.iterate_succ_apply',
      Nat.cast_succ, add_comm (n : ZMod s), sub_add_eq_sub_sub]

lemma iter_smul (n : ℕ) (c : ℂ) (x : H) :
    F.T^[n] (c • x) = c • F.T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

lemma iter_ne (n : ℕ) (x : H) (hx : x ≠ 0) : F.T^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact F.T.map_ne_zero_iff.mpr ih

variable [FiniteDimensional ℂ H] [Nontrivial H]

lemma joint : ∃ (j : ZMod r) (z : ZMod m → ℂ) (x : H),
    x ≠ 0 ∧ (∀ i, F.L i x = z i • x) ∧ (∀ i, F.P i x = if i = j then x else 0) := by
  have hex : ∃ j, LinearMap.range (F.P j) ≠ ⊥ := by
    by_contra! h
    have hz (j) : F.P j = 0 := LinearMap.range_eq_bot.mp (h j)
    have h1 := F.complete
    simp [hz] at h1
  obtain ⟨j, hj⟩ := hex
  have hinv : ∀ i x, x ∈ LinearMap.range (F.P j) → F.L i x ∈ LinearMap.range (F.P j) := by
    rintro i _ ⟨x, rfl⟩
    exact ⟨F.L i x, (F.preserves i j x).symm⟩
  obtain ⟨x, hx, hn, hL⟩ := common_vector F.commute univ _ hj hinv
  choose z hz using fun i => hL i (mem_univ i)
  refine ⟨j, z, x, hn, hz, ?_⟩
  obtain ⟨y, rfl⟩ := hx
  exact fun i => F.project i j y

omit [NeZero m] [NeZero r] in
lemma residues {a b : Fin (m.lcm r)}
    (hm : (a.val : ZMod m) = b.val) (hr : (a.val : ZMod r) = b.val) : a = b := by
  have hm' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  have hr' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
  apply Fin.ext
  have he : a.val ≡ b.val [MOD m.lcm r] := by
    rcases le_total a.val b.val with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hm') ((Nat.modEq_iff_dvd' h).mp hr'))
    · exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp hm'.symm) ((Nat.modEq_iff_dvd' h).mp hr'.symm))).symm
  exact he.eq_of_lt_of_lt a.isLt b.isLt

include F in
lemma lower : m.lcm r ≤ finrank ℂ H := by
  obtain ⟨j, z, x, hx, hL, hP⟩ := F.joint
  let v (k : Fin (m.lcm r)) := F.T^[k.val] x
  have hli : LinearIndependent ℂ v := by
    apply separate_independent v (fun k => F.iter_ne k.val x hx)
    intro a b hab
    by_cases hm : (a.val : ZMod m) = b.val
    · have hr : (a.val : ZMod r) ≠ b.val := fun he => hab (residues hm he)
      let t := j + (a.val : ZMod r)
      refine ⟨F.P t, fun k => if t - k.val = j then 1 else 0, ?_, ?_⟩
      · have hb : t - b.val ≠ j := fun h => hr (add_left_cancel (sub_eq_iff_eq_add.mp h))
        dsimp only; rw [ite_eq_left (show t - a.val = j from add_sub_cancel_right j _), ite_eq_right hb]
        exact one_ne_zero
      · intro k
        dsimp only [v]
        rw [F.shift_many _ F.shiftP, hP]
        split
        · rw [one_smul]
        · rw [zero_smul, Function.iterate_fixed (map_zero F.T)]
    · let t := (a.val : ZMod m)
      refine ⟨F.L t, fun k => z (t-k.val), ?_, ?_⟩
      · dsimp only; rw [show t - a.val = 0 from sub_self _]
        intro he
        apply F.free _ (sub_ne_zero.mpr hm) x hx
        rw [hL, hL, he]
      · intro k
        dsimp only [v]
        rw [F.shift_many _ F.shiftL, hL, F.iter_smul]
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

end Fibre
end SpectralMultiplicity
