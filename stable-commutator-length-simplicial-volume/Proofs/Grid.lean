module
public import Proofs.Separate
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
namespace Mesh
variable (M : Mesh)

abbrev number (e : ℕ) := M.m e ^ 3

def index (e : ℕ) : M.Box e ≃ Fin (M.number e) :=
  Fintype.equivFinOfCardEq (by simp [Box,number])

theorem num_ge (e : ℕ) : 8 ≤ M.number e :=
  Nat.pow_le_pow_left (M.size e) 3

def width' (R : ℕ → ℝ) (e : ℕ) : ℝ := R e / M.number e

theorem width_pos {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (e : ℕ) : 0 < M.width' R e := by
  have h := M.num_ge e
  have hn : 0 < M.number e := by omega
  exact div_pos (hR _) (by positivity)

theorem width_mul (R : ℕ → ℝ) (e : ℕ) : M.number e * M.width' R e = R e := by
  have h : 0 < M.number e := by have := M.num_ge e; omega
  exact mul_div_cancel₀ _ (by positivity)

def left (R : ℕ → ℝ) (i : M.Idx) :=
  R i.1 + ((M.index i.1 i.2).val : ℝ) * M.width' R i.1

def right (R : ℕ → ℝ) (i : M.Idx) := M.left R i + M.width' R i.1

def clip (R : ℕ → ℝ) (v : ℕ → ℝ) (i : M.Idx) :=
  max (M.left R i) (min (M.right R i) (v i.1))

theorem ends {R : ℕ → ℝ} (hr : ∀ i, 0 < R i) (v : ℕ → ℝ) (i : M.Idx) :
    R i.1 ≤ M.left R i ∧ M.left R i ≤ M.clip R v i ∧ M.clip R v i ≤ M.right R i := by
  have hw := M.width_pos hr i.1
  refine ⟨le_add_of_nonneg_right (by positivity),le_max_left _ _,?_⟩
  exact max_le (le_add_of_nonneg_right hw.le) (min_le_left _ _)

theorem tiles (x r h : ℝ) (hr : r ≤ x) (n : ℕ) (hn : 0 < n) (hu : x ≤ r + n*h) :
    ∃ k : Fin n, r + k.val*h ≤ x ∧ x ≤ r + k.val*h + h := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases small : x < r + n*h
    · have hp : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at small; linarith)
      obtain ⟨k,hk⟩ := ih hp small.le
      exact ⟨k.castSucc,hk⟩
    · refine ⟨Fin.last n,le_of_not_gt small,?_⟩
      simp only [Fin.val_last]
      push_cast at hu
      linarith

theorem captures {R v : ℕ → ℝ} (e : ℕ) (h : R e ≤ v e) (h' : v e ≤ 2 * R e) :
    ∃ b : M.Box e, M.clip R v ⟨e,b⟩ = v e := by
  obtain ⟨k,hk,hk'⟩ := tiles (v e) (R e) (M.width' R e) h (M.number e)
    (by have := M.num_ge e; omega) (by rw [M.width_mul]; linarith)
  refine ⟨(M.index e).symm k,?_⟩
  simp only [clip,right,left,Equiv.apply_symm_apply,min_eq_right hk',max_eq_right hk]

theorem relative {R : ℕ → ℝ} (hr : ∀ i, 0 < R i) (v : ℕ → ℝ)
    (i : M.Idx) {t : ℝ} (ht : M.right R i < t) (ht' : t < M.right R i + M.width' R i.1) :
    1 - 2 / (M.m i.1 : ℝ)^3 ≤ M.clip R v i / t ∧
    1/2 ≤ M.clip R v i / t ∧ M.clip R v i / t ≤ 1 := by
  obtain ⟨ha,hb,hc⟩ := M.ends hr v i
  have hw := M.width_pos hr i.1
  have he := hr i.1
  unfold right at ht ht' hc
  have tp : 0 < t := by linarith
  have n : (8:ℝ) ≤ (M.m i.1 : ℝ)^3 := by exact_mod_cast M.num_ge i.1
  have hn : 0 < (M.m i.1 : ℝ)^3 := by linarith
  have heq : M.width' R i.1 = R i.1 / (M.m i.1 : ℝ)^3 := by simp [width',number]
  have hw' : M.width' R i.1 ≤ t / (M.m i.1 : ℝ)^3 := by
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hn.le
  have hl : 1 - 2 / (M.m i.1 : ℝ)^3 ≤ M.clip R v i / t := by
    rw [le_div_iff₀ tp,sub_mul,one_mul,div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have hsmall : 2 / (M.m i.1 : ℝ)^3 ≤ 1/2 := by rw [div_le_iff₀ hn]; linarith
  exact ⟨hl,by linarith,(div_le_one tp).mpr (by linarith)⟩

end Mesh
end DiagonalAmalgam.Lattice
