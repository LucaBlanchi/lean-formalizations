module
public import Proofs.Necessity.Priority
public import Proofs.Denominator
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {d D j : ℕ} {p m : ℕ → ℕ} {P : Set (Fin d → ℝ)}

theorem period_dvd (hp : Polytope P D) (hd : 0 < D)
    (pos : ∀ i < d, 0 < p i) (prof : Profile p P) (hj : j < d) : p j ∣ D :=
  (dvd_lcm (mem_range.mpr hj)).trans (prof.bound hp hd pos)

theorem index_dvd (hp : Polytope P D) (hd : 0 < D)
    (ind : Indices m P) (hj : j ≤ d) : m j ∣ D := by
  apply (ind j (by simpa) _ hd).mp
  intro F hF _
  obtain ⟨x,hx⟩ := hF.1
  obtain ⟨z,hz,hg⟩ := hF.hits_grid hp.convex Set.Subset.rfl hp (hF.2.2.subset hx) hx dvd_rfl
  exact grid_meets hz hg

theorem chain (hp : Polytope P D) (hd : 0 < D)
    (ind : Indices m P) (hj : j < d) : m (j+1) ∣ m j := by
  have hm := Nat.pos_of_dvd_of_pos (index_dvd hp hd ind hj.le) hd
  apply (ind (j+1) (by simpa) _ hm).mp
  intro F hf eq
  exact meets_up hp ind (by simpa using hj.le) hm hf (by omega)

theorem last_index (ind : Indices m P) : m d = 1 := by
  apply Nat.eq_one_of_dvd_one
  apply (ind d (by simp) _ one_pos).mp
  intro F hf he
  have hh : (affineSpan ℝ F).direction = ⊤ := Submodule.eq_top_of_finrank_eq (by
    change dim F = _;simp [he])
  obtain ⟨z,hz⟩ := hf.1
  refine ⟨0,?_,by simpa using Grid.zero⟩
  have h : -z ∈ (affineSpan ℝ F).direction := by rw [hh];trivial
  simpa using (affineSpan ℝ F).vadd_mem_of_mem_direction h (subset_affineSpan ℝ F hz)

theorem mcmullen (hp : Polytope P D) (hd : 0 < D) (hne : P.Nonempty)
    (pos : ∀ i < d, 0 < p i) (prof : Profile p P) (ind : Indices m P) (hj : j < d) :
    p j ∣ m j := by
  have pd := fun i hi => period_dvd hp hd pos prof (j:=i) hi
  obtain ⟨c,pc,_,pp,eq⟩ := expansion prof hd pd
  have hm := Nat.pos_of_dvd_of_pos (index_dvd hp hd ind hj.le) hd
  obtain ⟨k,hk⟩ := simultaneous hp hd ind (by simpa using hj.le) hm
  let h := m j + k * D
  have hh : 0 < h := by unfold h;omega
  have t := order_bound hp hne hh hk
  rw [Fintype.card_fin] at t
  have e := t.replace (Nec.congr (Nec.congr eq h (d+1)) D j)
  have dvd := (pp j hj h).mp (read pc hd hh hj.le (by omega) e)
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (pd j hj) k)).mp dvd

end EhrhartCaps.Nec
