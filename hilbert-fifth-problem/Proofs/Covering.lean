module
public import Proofs.Bins
@[expose] public section
noncomputable section
namespace Gleason.Grid
open Classical Metric Set Topology
variable {N k n i D m : ℕ} {S : A} {x : V}

theorem count_sharp (q : V → Space m) {δ : ℝ} (p : 0 < δ)
    (apart : ∀ i < D, ∀ x y, x i = 0 → y i = N → label δ (q x) ≠ label δ (q y))
    (near : ∀ x y z, Cell (Finset.range D) x y → Cell (Finset.range D) x z →
      dist (q y) (q z) < δ) : D ≤ m := by
  let good := fun b i => i = D ∨ (i < D ∧ ∃ x : V, x i = 0 ∧ label δ (q x) = b)
  have ex (b) : ∃ i, good b i := ⟨D,Or.inl rfl⟩
  let c := fun x => Nat.find (ex (label δ (q x)))
  have cap (y) : c y ≤ D := Nat.find_min' (ex _) (Or.inl rfl)
  have lo (y i) (h : i < D) (e : y i = 0) : c y ≤ i :=
    Nat.find_min' (ex _) (Or.inr ⟨h,y,e,rfl⟩)
  have hi (y i) (h : i < D) (e : y i = N) : c y ≠ i := by
    intro w
    have a : good (label δ (q y)) (c y) := Nat.find_spec (ex _)
    rw [w] at a
    obtain (rfl|⟨_,x,hx,t⟩) := a
    · exact lt_irrefl _ h
    · exact apart i h x y hx e t
  obtain ⟨x,u⟩ := rainbow c D cap lo hi
  choose v a b using fun i : Fin (D+1) => u i.val (by omega)
  have j : Function.Injective (fun i => phase δ (q (v i))) := by
    intro i j e
    have t := close_phase p (near x _ _ (a i) (a j)) e
    apply Fin.ext
    rw [← b i,← b j]
    unfold c
    simp only [t]
  have z := Fintype.card_le_of_injective _ j
  simpa using z

def grid (D N : ℕ) (r : ℝ) (x : V) : Space D := fun j => min (x j) N * (r/N)

theorem bounded {r : ℝ} (p : 0 < r) (t : 0 < N) (x : V) :
    grid D N r x ∈ closedBall 0 r := by
  rw [mem_closedBall,dist_pi_le_iff p.le]
  intro j
  rw [Pi.zero_apply,dist_zero_right,Real.norm_eq_abs]
  unfold grid
  rw [abs_of_nonneg (by positivity)]
  have a : 0 < (N:ℝ) := by positivity
  calc
    _ ≤ (N:ℝ)*(r/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (x j) N)
      (by positivity)
    _ = r := by field_simp

theorem close {r : ℝ} (p : 0 < r) {x y z : V}
    (a : Cell (Finset.range D) x y) (b : Cell (Finset.range D) x z) :
    dist (grid D N r y) (grid D N r z) ≤ r/N := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ r/N)).mpr
  intro i
  specialize a i.val;specialize b i.val
  simp [i.isLt] at a b
  rw [Real.dist_eq,grid,grid,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r/N)]
  apply mul_le_of_le_one_left (by positivity)
  have u : (min (y i) N : ℝ) ≤ min (z i : ℝ) N + 1 := by exact_mod_cast
    (show min (y i) N ≤ min (z i) N + 1 by omega)
  have v : (min (z i) N : ℝ) ≤ min (y i : ℝ) N + 1 := by exact_mod_cast
    (show min (z i) N ≤ min (y i) N + 1 by omega)
  simp only [Nat.cast_min]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem dimension_sharp (f : Space D → Space m) {K : Set (Space D)} (k : K ∈ 𝓝 0)
    (h : ContinuousOn f K) (j : InjOn f K) : D ≤ m := by
  obtain ⟨r,p,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp k
  have a := isCompact_closedBall (0:Space D) r
  obtain ⟨δ,t,w⟩ := separate f a (h.mono b) (j.mono b) p
  let t' := δ/((m:ℝ)+1)
  have ht : 0 < t' := by unfold t';positivity
  have sm : (m+1:ℝ)*t'=δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨η,s,z⟩ := Metric.uniformContinuousOn_iff.mp
    (a.uniformContinuousOn_of_continuous (h.mono b)) t' ht
  obtain ⟨N,l⟩ := exists_nat_gt (r/η)
  have v : 0 < (N:ℝ) := lt_trans (by positivity) l
  have g : 0 < N := by exact_mod_cast v
  have u : r/N < η := (div_lt_iff₀ v).mpr (by rw [mul_comm];exact (div_lt_iff₀ s).mp l)
  have d := bounded (D:=D) p g
  apply count_sharp (N:=N) (fun y => f (grid D N r y)) ht
  · intro i hi x y hx hy e
    have pr := (dist_le_pi_dist _ _ (⟨i,hi⟩ : Fin D)).trans_lt (w _ (d x) _ (d y) (by simpa only [sm] using label_small ht e))
    simp [grid,hx,hy,Real.dist_eq,abs_of_pos p,mul_div_cancel₀ _ v.ne'] at pr
  · exact fun _ y z' a' b' => z _ (d y) _ (d z') ((close p a' b').trans_lt u)
end Gleason.Grid
