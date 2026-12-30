module

public import Proofs

/-! Convex realization of period and index data, and optimal denominators. -/
@[expose] public section
namespace EhrhartCaps
open Finset
variable {d D : ℕ} {p : ℕ → ℕ} {P : Set (Fin d → ℝ)}

theorem period_cap {a i : ℕ} (ha : 0 < a) (hi : i < d) :
    Isolate a d i (fun n => -((n:ℚ)^i * Int.fract ((n:ℚ)/(a+1)))) := by
  exact isolate_period ha hi

theorem cancelled_cap {a i : ℕ} (ha : 0 < a) (hi : i + 2 ≤ d) :
    Isolate a d i 0 := by
  exact isolate_null ha hi

theorem rational_ehrhart (r : ℕ) (h : Polytope P D) :
    IsPolynomial (fun n => L P (n*D+r)) := by
  exact residue_poly r h

theorem period_and_index_sequences {m : ℕ → ℕ} (hd : 0 < d)
    (hp : ∀ i < d, 0 < p i) (hm : ∀ i < d, 0 < m i) (ht : m d = 1)
    (hc : ∀ i < d, m (i+1) ∣ m i) (hpm : ∀ i < d, p i ∣ m i)
    (he : p (d-1) = m (d-1)) (s : Bool) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P (m 0) ∧ Indices m P := by
  exact prescribe_both hd hp hm ht hc hpm he s

theorem optimal_denominator (hd : 0 < d) (hp : ∀ i < d, 0 < p i) (s : Bool) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P ((range d).lcm p) ∧
      Indices (fun i => ((range d).filter (i ≤ ·)).lcm p) P := by
  have hm : 0 < (range d).lcm p :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => (hp i (mem_range.mp hi)).ne')
  have he : d = 1 → (range d).lcm p = p 0 := by rintro rfl;simp
  have h := prescribed_indices hd hp s hm dvd_rfl he
  have e : (fun i => if i = 0 then (range d).lcm p else ((range d).filter (i ≤ ·)).lcm p) =
      fun i => ((range d).filter (i ≤ ·)).lcm p := by
    funext i;by_cases hi : i = 0 <;> simp [hi]
  rw [e] at h
  exact h

theorem denominator_bound (h : Profile p P) (hP : Polytope P D) (hD : 0 < D)
    (hp : ∀ i < d, 0 < p i) : (range d).lcm p ∣ D := by
  exact h.bound hP hD hp

theorem all_multiples (hd : 2 ≤ d) (hp : ∀ i < d, 0 < p i) (s : Bool)
    (hD : 0 < D) (hq : (range d).lcm p ∣ D) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P D ∧
      Indices (fun i => if i = 0 then D else ((range d).filter (i ≤ ·)).lcm p) P ∧
      ∀ N : ℕ, 0 < N → Polytope P N → D ∣ N := by
  obtain ⟨P,h0,hs,hf,hp,hP,hi⟩ := prescribed_indices (by omega) hp s hD hq (by omega)
  refine ⟨P,h0,hs,hf,hp,hP,hi,fun N hN h => ?_⟩
  apply (hi 0 (Nat.zero_le _) N hN).mp
  intro F hF _
  obtain ⟨x,hx⟩ := hF.1
  obtain ⟨z,hz,hg⟩ := hF.hits_grid h.convex Set.Subset.rfl h (hF.2.2.subset hx) hx dvd_rfl
  exact grid_meets hz hg

theorem classification {m : ℕ → ℕ} (hd : 0 < d)
    (hp : ∀ i ≤ d, 0 < p i) (hm : ∀ i ≤ d, 0 < m i) (s : Bool) :
    (∃ (P : Set (Fin d → ℝ)) (D : ℕ), 0 < D ∧ Polytope P D ∧ (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ FirstPeriods p P ∧ FirstIndices m P) ↔
    p d = 1 ∧ m d = 1 ∧ (∀ i < d, m (i+1) ∣ m i) ∧ (∀ i < d, p i ∣ m i) ∧
      p (d-1) = m (d-1) := by
  have hp' : ∀ i < d, 0 < p i := fun i hi => hp i hi.le
  constructor
  · rintro ⟨Q,N,hN,hQ,hi,_,fp,fi⟩
    have ind := Nec.exact_indices fi
    have ne := hi.mono interior_subset
    obtain ⟨top,prof⟩ := Nec.normalize hQ hN ne fp ind
    exact ⟨top,Nec.last_index ind,fun _ => Nec.chain hQ hN ind,
      fun _ => Nec.mcmullen hQ hN ne hp' prof ind,
      Nec.last_period hQ hN hi hp' prof ind (by omega)⟩
  rintro ⟨one,ht,hc,hpm,he⟩
  obtain ⟨Q,hi,hs,_,prof,hQ,ind⟩ := period_and_index_sequences hd hp'
    (fun i h => hm i h.le) ht hc hpm he s
  exact ⟨Q,m 0,hm 0 (Nat.zero_le _),hQ,hi,hs,Nec.standard_periods hp' one prof,
    Nec.standard_indices ind hm⟩

theorem simultaneous_lower {m : ℕ → ℕ} (hP : Polytope P D) (hD : 0 < D)
    (hi : (interior P).Nonempty) (fp : FirstPeriods p P) (fi : FirstIndices m P)
    (k : ℕ) (hk : k ≤ d) : ((range (d+1)).filter (k ≤ ·)).lcm p ∣ m k := by
  have ind := Nec.exact_indices fi
  have ne := hi.mono interior_subset
  obtain ⟨ht,prof⟩ := Nec.normalize hP hD ne fp ind
  obtain ⟨_,_,hp⟩ := fp
  have le := Nec.lower hP hD ne (fun i h => (hp i h.le).1.1) prof ind k
  rw [range_add_one,filter_insert,ite_eq_left hk,lcm_insert,ht]
  simpa using le

end EhrhartCaps
