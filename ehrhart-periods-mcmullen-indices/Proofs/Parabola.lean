module

public import Proofs.Normal
import Mathlib.Tactic.Linarith

/-! Two integer shears accommodate simultaneously the original placements,
their reflections, and an integral box at the origin. -/

@[expose] public section
namespace EhrhartCaps
open Filter Set
variable {ι : Type} [DecidableEq ι] {D b : ℕ} {i j : ι}

theorem large_nat {p : ℝ → Prop} (h : ∀ᶠ n : ℝ in atTop, p n) : ∃ n : ℕ, p n := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact ⟨n,hr n hn.le⟩

def vertex (i j : ι) (s : Fin b) : ι → ℝ :=
  (s.val:ℝ) • Pi.single i 1 + ((s.val:ℝ)^2-b^2) • Pi.single j 1

theorem vertex_grid (i j : ι) (s : Fin b) : Grid (vertex i j s) :=
  ((Grid.unit i).mul s.val).add ((Grid.unit j).integer ⟨(s.val:ℤ)^2-b^2,by push_cast;rfl⟩)

theorem vertex_left (hij : i ≠ j) (s : Fin b) : vertex i j s i = s.val := by
  simp [vertex,hij]

theorem vertex_right (hij : i ≠ j) (s : Fin b) : vertex i j s j = (s.val:ℝ)^2-b^2 := by
  simp [vertex,hij.symm]

def incline (i j : ι) (s : Fin b) (w : ι → ℝ) := w j - 2*s.val*w i

theorem pos_vertex (hij : i ≠ j) (s : Fin b) :
    0 < incline i j s (-vertex i j s) := by
  simp only [incline,Pi.neg_apply,vertex_right hij,vertex_left hij]
  have h : (0:ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  nlinarith [sq_pos_of_pos h]

theorem pos_diff (hij : i ≠ j) (s t : Fin b) (hne : s ≠ t) :
    0 < incline i j s (vertex i j t - vertex i j s) := by
  simp only [incline,Pi.sub_apply,vertex_right hij,vertex_left hij]
  have he : (t.val:ℝ) ≠ s.val := by exact_mod_cast Fin.val_ne_of_ne hne.symm
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

theorem pos_antipode (hij : i ≠ j) (s t : Fin b) :
    0 < incline i j s (-vertex i j t - vertex i j s) := by
  simp only [incline,Pi.sub_apply,Pi.neg_apply,vertex_right hij,vertex_left hij]
  have h : (t.val:ℝ) < b := by exact_mod_cast t.isLt
  nlinarith [Nat.cast_nonneg (α:=ℝ) t.val,show (0:ℝ) ≤ s.val*t.val by positivity]

def inclineEquiv (hij : i ≠ j) (s : Fin b) :=
  shear i ((-(2:ℝ)*s.val) • Pi.single j 1) (by simp [hij])

theorem incline_unimod (hij : i ≠ j) (s : Fin b) : Unimod (inclineEquiv hij s) :=
  shear_unimod _ _ _ ((Grid.unit j).integer ⟨-(2:ℤ)*s.val,by push_cast;rfl⟩)

def move (hij : i ≠ j) (s : Fin b) (M : ℕ) :=
  (inclineEquiv hij s).trans (shear j ((M:ℝ) • Pi.single i 1) (by simp [hij.symm]))

theorem move_unimod (hij : i ≠ j) (s : Fin b) (M : ℕ) : Unimod (move hij s M) :=
  (incline_unimod hij s).trans (shear_unimod _ _ _ ((Grid.unit i).mul M))

theorem move_eq (hij : i ≠ j) (s : Fin b) (M : ℕ) (w : ι → ℝ) :
    move hij s M w = inclineEquiv hij s w + ((M:ℝ)*incline i j s w) • Pi.single i 1 := by
  have eq : inclineEquiv hij s w j = incline i j s w := by
    change (w + w i • ((-(2:ℝ)*s.val) • Pi.single j 1) : ι → ℝ) j = _
    simp [incline];ring
  change inclineEquiv hij s w + inclineEquiv hij s w j • ((M:ℝ) • Pi.single i 1) = _
  rw [eq,smul_smul,mul_comm]

theorem aim {C : Cut ι} (hij : i ≠ j) (s : Fin b) (h : Deep C (Pi.single i 1)) :
    ∃ e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), Unimod e ∧ Reach C (e (-vertex i j s)) ∧
      (∀ t : Fin b, s ≠ t → Reach C (e (vertex i j t - vertex i j s))) ∧
      (∀ t : Fin b, Reach C (e (-vertex i j t - vertex i j s))) := by
  let R (w : ι → ℝ) (u : ℝ) :=
    Reach C (inclineEquiv hij s w + (u * incline i j s w) • Pi.single i 1)
  have he (w : ι → ℝ) (hw : 0 < incline i j s w) : ∀ᶠ u in atTop, R w u :=
    (tendsto_id.atTop_mul_const hw).eventually (h _)
  have e : ∀ᶠ u : ℝ in atTop, R (-vertex i j s) u ∧
      (∀ t : Fin b, s ≠ t → R (vertex i j t - vertex i j s) u) ∧
      (∀ t : Fin b, R (-vertex i j t - vertex i j s) u) := by
    exact (he _ (pos_vertex hij s)).and ((eventually_all.mpr fun t =>
      eventually_all.mpr fun e => he _ (pos_diff hij s t e)).and (eventually_all.mpr fun t =>
        he _ (pos_antipode hij s t)))
  obtain ⟨M,hM⟩ := large_nat e
  exact ⟨move hij s M, move_unimod hij s M,by simpa only [move_eq,R] using hM⟩

end EhrhartCaps
