module
public import Proofs.SymmetricSum
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

/-- Replace one of m factors at a time. Both widths are needed, since
a mixed product can have as few as one copy of either endpoint. -/
theorem fill_step {m D : ℕ} (hm : 0 < m) {a b c d : ℝ} (ha : Icc a b ⊆ symY D)
    (hc : Icc c d ⊆ symY D) (hw : c-a ≤ m*(b-a)) (hw' : c-a ≤ m*(d-c)) :
    Icc (m*a) (m*c) ⊆ symY (m*D) := by
  let f (i : ℕ) := ((m:ℝ)-i)*a+i*c
  have pm : 0 < (m:ℝ) := by positivity
  intro x hx
  obtain ⟨hl,hu⟩ := hx
  have ha' (i : ℕ) (hi : i < m) (h : f i ≤ x) (h' : x ≤ f (i+1)) :
      x ∈ symY (m*D) := by
    let y := (x-f i)/m
    have py : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) pm.le
    have hu : x-f i ≤ c-a := by unfold f at *;push_cast at h';linarith
    have hy : y ≤ b-a := (div_le_iff₀ pm).mpr (by linarith)
    have hy' : y ≤ d-c := (div_le_iff₀ pm).mpr (by linarith)
    have he := add_symY _ _ _ _
      (times_symY (ha (show a+y ∈ Icc a b from ⟨by linarith,by linarith⟩)) (m-i))
      (times_symY (hc (show c+y ∈ Icc c d from ⟨by linarith,by linarith⟩)) i)
    rw [← Nat.add_mul,Nat.sub_add_cancel hi.le,Nat.cast_sub hi.le] at he
    have eq : ((m:ℝ)-i)*(a+y)+i*(c+y) = x := by
      have hyx : y*m = x-f i := div_mul_cancel₀ _ pm.ne'
      unfold f at hyx
      linarith
    rwa [eq] at he
  by_contra hn
  have gt (i : ℕ) (hi : i ≤ m) : f i ≤ x := by
    induction i with
    | zero => simpa [f]
    | succ i ih =>
      exact le_of_not_ge (fun q => hn (ha' i hi (ih (by omega)) q))
  exact hn (ha' (m-1) (by omega) (gt _ (by omega))
    (by rw [Nat.sub_add_cancel hm];simpa [f]))

theorem fill_limit {m D N : ℕ} (hm : 0 < m) (a b : ℕ → ℝ)
    (ht : Tendsto a atTop (nhds (D:ℝ))) (hb : ∀ n ≥ N, Icc (a n) (b n) ⊆ symY D)
    (hw : ∀ n ≥ N, ∀ j ∈ Icc n (n+1), a (n+1)-a n ≤ m*(b j-a j)) :
    Icc (m*a N) ↑(m*D) ⊆ symY (m*D) := by
  rintro x ⟨hx,hx'⟩
  rcases hx'.eq_or_lt with h|h
  · rw [h];exact unit_symY _
  rw [Nat.cast_mul] at h
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop (N+1)).and
    ((ht.const_mul (m:ℝ)).eventually (lt_mem_nhds h))).exists
  have aux (n : ℕ) (hn : N+1 ≤ n) (he : x ≤ m*a n) : x ∈ symY (m*D) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact fill_step hm (hb N le_rfl) (hb _ (by omega)) (hw N le_rfl N ⟨le_rfl,by omega⟩)
        (hw N le_rfl (N+1) ⟨by omega,le_rfl⟩) ⟨hx,he⟩
    | succ n hn ih =>
      rcases le_total x (m*a n) with h|h
      · exact ih h
      · exact fill_step hm (hb n (by omega)) (hb (n+1) (by omega))
          (hw n (by omega) n ⟨le_rfl,by omega⟩) (hw n (by omega) (n+1) ⟨by omega,le_rfl⟩) ⟨h,he⟩
  exact aux k hk (le_of_lt hk')

end
end SpectralRadii.Walk
