module
public import Proofs.Chart

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice

def side (e : ℕ) : ℝ := (1/2)^e / 8

theorem side_pos (e : ℕ) : 0 < side e := by unfold side; positivity

theorem side_le (e : ℕ) : side e ≤ 1/8 := by
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

theorem side_lt {i j : ℕ} (h : i < j) : 2 * side j ≤ side i := by
  have he : (1/2:ℝ)^j ≤ (1/2:ℝ)^(i+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [pow_succ] at he
  unfold side; linarith

structure Mesh where
  m : ℕ → ℕ
  h : ℕ → ℝ
  pos : ∀ i, 0 < h i
  size : ∀ i, 2 ≤ m i
  width : ∀ i, m i * h i = side i
  angle : ∀ i, 2 * (2 / (m i : ℝ)^3) ≤ (h i / 2)^2

theorem mesh_exists : Nonempty Mesh := by
  choose m hm using (fun i => exists_nat_gt (16 / (side i)^2 + 2))
  have hs (i) : 2 ≤ m i := by
    have := hm i
    have he : (2 : ℝ) ≤ m i := by linarith [show (0:ℝ) ≤ 16 / side i ^ 2 by positivity]
    exact_mod_cast he
  have hp (i) : 0 < (m i : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hs i)
  refine ⟨m,fun i => side i / m i,fun i => div_pos (side_pos i) (hp i),hs,
    fun i => by simp [mul_div_cancel₀ _ (hp i).ne'],?_⟩
  intro i
  have h := side_pos i
  have hl : 16 < m i * side i ^ 2 :=
    (div_lt_iff₀ (by positivity)).mp (by linarith [hm i])
  have := hp i
  field_simp
  nlinarith

namespace Mesh
variable (M : Mesh)

abbrev Box (e : ℕ) := Fin 3 → Fin (M.m e)
abbrev Idx := Σ e, M.Box e

def offset (e : ℕ) (k : Fin 3) : ℝ := if k = 0 then 2 * side e else 0

def middle (i : M.Idx) : Chart :=
  fun k => offset i.1 k + ((i.2 k).val + (1/2:ℝ)) * M.h i.1

theorem width_le (e) : M.h e ≤ side e := by
  rw [← M.width]
  exact le_mul_of_one_le_left (M.pos _).le (by exact_mod_cast (by have := M.size e; omega : 1 ≤ M.m e))

theorem middle_bounds (i : M.Idx) (k : Fin 3) :
    offset i.1 k + M.h i.1 / 2 ≤ M.middle i k ∧
    M.middle i k ≤ offset i.1 k + side i.1 - M.h i.1 / 2 := by
  have hk : ((i.2 k).val : ℝ) + 1 ≤ M.m i.1 := by exact_mod_cast (i.2 k).isLt
  have hn := M.pos i.1
  unfold middle
  constructor
  · nlinarith [show 0 ≤ ((i.2 k).val : ℝ) by positivity]
  · nlinarith [mul_le_mul_of_nonneg_right hk hn.le,M.width i.1]

theorem middle_small (i : M.Idx) (k : Fin 3) : |M.middle i k| ≤ 1/2 := by
  have h := M.middle_bounds i k
  have := side_pos i.1
  have := side_le i.1
  have := M.pos i.1
  rw [abs_le]
  unfold offset at h
  split at h <;> constructor <;> linarith

def Near (u : M.Idx → V) := ∀ i, ∀ k : Fin 3, |u i k.castSucc - M.middle i k| < M.h i.1 / 4

theorem strip {u : M.Idx → V} (hu : M.Near u) (i : M.Idx) :
    2 * side i.1 < u i 0 ∧ u i 0 < 3 * side i.1 := by
  have h := abs_lt.mp (hu i 0)
  have he := M.middle_bounds i 0
  simp [offset] at h he
  constructor <;> linarith [M.pos i.1]

end Mesh
end DiagonalAmalgam.Lattice
