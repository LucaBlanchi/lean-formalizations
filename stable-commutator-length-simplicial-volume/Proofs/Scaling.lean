module
public import Proofs.Gluing
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
variable {G H B K : Type*} [Group G] [Group H] [Group B] [Group K]

theorem QM.scale {q : Dual G} {d : ℝ} (hq : QM d q) (c : ℝ) (hc : 0 ≤ c) :
    QM (c*d) (c • q) := by
  constructor
  · intro x n
    simp [hq.power]
    ring
  · intro g x
    simp [hq.conj]
  · intro x y
    simp only [LinearMap.smul_apply,smul_eq_mul,← mul_add,← mul_sub,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hq.defect _ _) hc

theorem glue_pos {l : B →* G} {r : B →* H} {i : G →* K} {j : H →* K}
    (h : Adjustment l r i j) {d : ℝ} (hd : 0 < d)
    (p : Dual G) (q : Dual H) (hp : QM d p) (hq : QM d q)
    (he : p.comp (push l) = q.comp (push r)) :
    ∃ u : Dual K, QM d u ∧ u.comp (push i) = p ∧ u.comp (push j) = q := by
  have h₁ : QM 1 (d⁻¹ • p) := by
    simpa [hd.ne'] using hp.scale d⁻¹ (inv_nonneg.mpr hd.le)
  have h₂ : QM 1 (d⁻¹ • q) := by
    simpa [hd.ne'] using hq.scale d⁻¹ (inv_nonneg.mpr hd.le)
  obtain ⟨u,hu,hu₁,hu₂⟩ := glue_one h _ _ h₁ h₂ (by rw [LinearMap.smul_comp,he]; rfl)
  refine ⟨d • u,by simpa using hu.scale d hd.le,?_,?_⟩
  · rw [LinearMap.smul_comp,hu₁,smul_inv_smul₀ hd.ne']
  · rw [LinearMap.smul_comp,hu₂,smul_inv_smul₀ hd.ne']

def character (q : Dual G) (hq : QM 0 q) : G →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (q (atom x))
  map_one' := by rw [hq.one]; rfl
  map_mul' x y := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_+_)
    rw [(sub_eq_zero.mp (abs_nonpos_iff.mp (hq.defect x y))).symm]
    rfl

def evaluate (p : G →* Multiplicative ℝ) : Dual G :=
  Finsupp.linearCombination ℝ (fun x => (p x).toAdd)

@[simp] theorem eval_atom (p : G →* Multiplicative ℝ) (x : G) :
    evaluate p (atom x) = (p x).toAdd := by simp [evaluate,atom]

theorem eval_zero (p : G →* Multiplicative ℝ) : QM 0 (evaluate p) := by
  constructor <;> intros <;> simp [zsmul_eq_mul]
end DiagonalAmalgam
