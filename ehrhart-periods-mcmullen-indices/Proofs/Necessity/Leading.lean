module
public import Proofs.Necessity.First

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {d D j : ℕ} {p m : ℕ → ℕ} {P : Set (Fin d → ℝ)}

theorem normalize (hp : Polytope P D) (hd : 0 < D) (hne : P.Nonempty)
    (fp : FirstPeriods p P) (ind : Indices m P) : p d = 1 ∧ Profile p P := by
  obtain ⟨c,hc,h⟩ := fp
  let R := D * (range (d+1)).lcm p
  have hr : 0 < R := Nat.mul_pos hd (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi =>
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))).1.1.ne'))
  have dv (i) (hi : i ≤ d) : p i ∣ R := dvd_mul_of_dvd_right
    (dvd_lcm (mem_range.mpr (Nat.lt_succ_of_le hi))) _
  have per (i) (hi : i ≤ d) := (exact_periods (h i hi) R).mpr (dv i hi)
  have pl : Polytope P R := by
    obtain ⟨V,hV,hg⟩ := hp
    exact ⟨V,hV,fun i hi => enlarge (hg i hi) (dvd_mul_right _ _)⟩
  have hl := last_index ind
  obtain ⟨k,hk⟩ := simultaneous pl hr ind (j:=d) (by simp) (by omega)
  let t := m d+k*R
  have ht : 0 < t := by unfold t;omega
  have e := order_bound pl hne ht hk
  rw [Fintype.card_fin] at e
  have eq : liftNat (L P) =ᶠ[atTop] ∑ j ∈ range (d+1), term (periodic R (c j)) j := by
    filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
    lift n to ℕ using hn
    simp only [liftNat,ite_eq_right (not_lt.mpr (Int.natCast_nonneg n)),Int.toNat_natCast,hc,Finset.sum_apply]
    apply sum_congr rfl
    intro i hi
    rw [term,periodic_nat (per i (by have := mem_range.mp hi;omega)),Int.cast_natCast]
  have en := e.replace (Nec.congr (Nec.congr eq t (d+1)) R d)
  have pe := read (d:=d) (c:=fun i => periodic R (c i)) (fun _ _ => per_periodic _ _)
    hr ht le_rfl (Nat.lt_succ_self _) en
  have dt : p d ∣ t := by
    apply (exact_periods (h d le_rfl) _).mp
    intro n
    rw [← periodic_nat (per d le_rfl) (n+t),← periodic_nat (per d le_rfl) n,Nat.cast_add]
    exact pe n
  have one : p d = 1 := Nat.eq_one_of_dvd_one
    (hl ▸ (Nat.dvd_add_left (dvd_mul_of_dvd_right (dv d le_rfl) k)).mp dt)
  exact ⟨one,c,hc,fun n => by
    simpa using (exact_periods (h d le_rfl) n).mpr (by simp [one]) 0,
    fun i hi => exact_periods (h i hi.le)⟩

theorem standard_periods (pos : ∀ i < d, 0 < p i) (one : p d = 1) (prof : Profile p P) :
    FirstPeriods p P := by
  obtain ⟨c,hc,ht,hp⟩ := prof
  refine ⟨c,hc,fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|e
  · rw [one]
    exact ⟨⟨by decide,fun n => (ht _).trans (ht n).symm⟩,fun k hk => hk.1⟩
  exact ⟨⟨pos i e,(hp i e _).mpr dvd_rfl⟩,fun k hk => Nat.le_of_dvd hk.1 ((hp i e k).mp hk.2)⟩

theorem lower (hp : Polytope P D) (hd : 0 < D) (hne : P.Nonempty)
    (pos : ∀ i < d, 0 < p i) (prof : Profile p P) (ind : Indices m P) (k : ℕ) :
    ((range d).filter (k ≤ ·)).lcm p ∣ m k := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨lt,le⟩ := mem_filter.mp hi
  have hl := mem_range.mp lt
  apply (mcmullen hp hd hne pos prof ind hl).trans
  clear lt hi
  induction i, le using Nat.le_induction with
  | base => exact dvd_rfl
  | succ i _ ih => exact (chain hp hd ind (by omega : i < d)).trans (ih (by omega))

end EhrhartCaps.Nec
