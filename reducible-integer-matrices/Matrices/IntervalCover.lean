module

public import Matrices.Spacing

@[expose] public section


namespace Matrices

open Polynomial

/-- Cover a closed interval of T+1 integers by consecutive chunks of D+1
integers. The last chunk may extend past the right endpoint. -/
theorem card_filter_Icc_of_short_bound
    {m D : ℕ} (a : ℤ) (T : ℕ) (p : ℤ → Prop) [DecidablePred p]
    (h : ∀ b : ℤ, ((Finset.Icc b (b + D)).filter p).card ≤ m) :
    ((Finset.Icc a (a + T)).filter p).card ≤ (T / (D + 1) + 1) * m := by
  let start (i : ℕ) : ℤ := a + ↑(i * (D + 1))
  let chunk (i : ℕ) := (Finset.Icc (start i) (start i + D)).filter p
  let indices := Finset.range (T / (D + 1) + 1)
  have hc : (Finset.Icc a (a + T)).filter p ⊆ indices.biUnion chunk := by
    intro x hx
    obtain ⟨hxI,hxp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hxI
    let u := (x - a).toNat
    let i := u / (D + 1)
    have hu : u ≤ T := by unfold u; omega
    have hi : i ∈ indices := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hu))
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hxp⟩⟩
    have h1 : i * (D + 1) ≤ u := Nat.div_mul_le_self u _
    have h2 : u < (i+1) * (D + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul, Nat.one_mul] at h2
    have he : u = (x - a).toNat := rfl
    unfold start
    omega
  calc
    _ ≤ (indices.biUnion chunk).card := Finset.card_le_card hc
    _ ≤ ∑ i ∈ indices, (chunk i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ indices, m := Finset.sum_le_sum fun i _ => h (start i)
    _ = _ := by simp [indices]

/-- §5. For a monic polynomial of degree m, at most m solutions modulo q
occur per chunk when D to the number of pairs is below the modulus. -/
theorem card_roots_mod_interval
    {m D : ℕ} (a q : ℤ) (T : ℕ) {P : ℤ[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (hD : D ^ ((m+1).choose 2) < q.natAbs) :
    ((Finset.Icc a (a + T)).filter fun x => q ∣ P.eval x).card ≤
      (T / (D + 1) + 1) * m := by
  exact card_filter_Icc_of_short_bound a T (fun x => q ∣ P.eval x)
    (fun b => card_roots_mod_short_interval b q hP hm hD)

end Matrices
