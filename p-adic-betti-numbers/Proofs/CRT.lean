module

public import Proofs.Residues

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p a u v : ℕ}

theorem solve_mod (m b r : ℕ) (hm : 0 < m) (h : Nat.Coprime b m) :
    ∃ k : ℕ, m ∣ b*k + r := by
  let : NeZero m := ⟨hm.ne'⟩
  let x : ZMod m := (b : ZMod m)⁻¹ * (-r)
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  unfold x
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime b m).mpr h),
    one_mul, neg_add_cancel]

theorem coprime_neg (ha : 0 < a) {d : ℕ}
    (hu : ¬ p ∣ u) (hd : p^a ∣ d + u) : ¬ p ∣ d := by
  intro e
  exact hu ((Nat.dvd_add_iff_right e).mpr ((dvd_pow_self _ ha.ne').trans hd))

/-- The two positive differences can be chosen to have precisely the prescribed
common prime factors. The second difference is M(1+δk), with M the product
of the prescribed primes and δ the first difference. -/
theorem exact_factors (hp : p.Prime) (ha : 0 < a) (hu : ¬ p ∣ u) (hv : ¬ p ∣ v)
    (L : Finset ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q ≠ p) :
    ∃ δ δ' : ℕ, 0 < δ ∧ 0 < δ' ∧ p^a ∣ δ + u ∧ p^a ∣ δ' + v ∧
      ∀ q : ℕ, q.Prime → (q ∣ δ ∧ q ∣ δ' ↔ q ∈ L) := by
  let M := ∏ q ∈ L, q
  have div (q : ℕ) (hq : q.Prime) : q ∣ M ↔ q ∈ L := by
    rw [show M = L.prod id by rfl, hq.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨x,hx,he⟩
      exact (Nat.prime_dvd_prime_iff_eq hq (hL _ hx).1).mp he ▸ hx
    · intro h
      exact ⟨q,h,dvd_refl q⟩
  have hM : Nat.Coprime M p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd, div p hp]
    exact fun h => (hL _ h).2 rfl
  obtain ⟨k,hk⟩ := solve_mod (p^a) M u (Nat.pow_pos hp.pos) (hM.pow_right _)
  let δ := M * k
  have hδ : ¬ p ∣ δ := coprime_neg ha hu hk
  obtain ⟨j,hj⟩ := solve_mod (p^a) (M*δ) (M+v) (Nat.pow_pos hp.pos)
    ((hM.mul_left (hp.coprime_iff_not_dvd.mpr hδ).symm).pow_right _)
  let δ' := M * (1+δ*j)
  have he : p^a ∣ δ' + v := by
    rw [show δ' + v = M*δ*j + (M+v) by unfold δ'; ring]
    exact hj
  have hδ' : ¬ p ∣ δ' := coprime_neg ha hv he
  refine ⟨δ,δ',Nat.pos_of_ne_zero (fun e => hδ (e ▸ dvd_zero _)),
    Nat.pos_of_ne_zero (fun e => hδ' (e ▸ dvd_zero _)),hk,he,?_⟩
  intro q hq
  rw [← div q hq]
  constructor
  · rintro ⟨hd,hd'⟩
    rcases (hq.dvd_mul.mp hd') with h|h
    · exact h
    · have h1 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd j)).mpr h
      exact False.elim (hq.ne_one (Nat.dvd_one.mp h1))
  · intro hm
    exact ⟨dvd_mul_of_dvd_left hm k,dvd_mul_of_dvd_left hm _⟩

theorem new_residue (ha : 0 < a) (hu : ¬ p ∣ u)
    {d m : ℕ} (hd : 0 < d) (he : p^a ∣ d + u) (ham : a ≤ m) (hm : d < p^m) :
    0 < p^m - d ∧ p^m - d < p^m ∧ ¬ p ∣ p^m-d ∧ p^m-d ≡ u [MOD p^a] := by
  have e : p^m-d ≡ u [MOD p^a] := by
    apply Nat.ModEq.add_left_cancel' d
    rw [Nat.add_sub_of_le hm.le]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p ham)).trans (Nat.modEq_zero_iff_dvd.mpr he).symm
  exact ⟨by omega,by omega,fun h => hu ((e.dvd_iff (dvd_pow_self p ha.ne')).mp h),e⟩

end PadicBetti
