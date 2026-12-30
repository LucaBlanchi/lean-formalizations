module
public import Proofs.Necessity.Linear

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
  {u v : ι → ℝ} {a b : ℝ}

def Goes (P : Set (ι → ℝ)) (x u : ι → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → t ≤ a → x + t • u ∈ P

theorem goes (hp : Convex ℝ P) (hx : x ∈ P) (hy : y ∈ P) : Goes P x (y-x) :=
  ⟨1,one_pos,fun _ ha hb => hp.add_smul_sub_mem hx hy ⟨ha,hb⟩⟩

theorem Goes.scale (g : Goes P x u) (ha : 0 ≤ a) : Goes P x (a • u) := by
  obtain ⟨c,hc,g⟩ := g
  rcases ha.eq_or_lt with h|h
  · subst a
    exact ⟨1,one_pos,fun t _ _ => by simpa using g 0 le_rfl hc.le⟩
  refine ⟨c/a,div_pos hc h,fun t ht he => ?_⟩
  rw [smul_smul]
  exact g _ (mul_nonneg ht h.le) ((le_div_iff₀ h).mp he)

theorem Goes.plus (gu : Goes P x u) (gv : Goes P x v) (hp : Convex ℝ P) : Goes P x (u+v) := by
  obtain ⟨c,hc,gu⟩ := gu
  obtain ⟨d,hd,gv⟩ := gv
  refine ⟨min c d/2,by positivity,fun t ht he => ?_⟩
  have ha := gu (2*t) (by positivity) (by linarith only [he,min_le_left c d])
  have hb := gv (2*t) (by positivity) (by linarith only [he,min_le_right c d])
  convert hp ha hb (a:=(1:ℝ)/2) (b:=(1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num) using 1
  ext i; simp; ring

def dirs (hp : Convex ℝ P) (hx : x ∈ P) : Submodule ℝ (ι → ℝ) where
  carrier := {u | Goes P x u ∧ Goes P x (-u)}
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.plus hv.1 hp,by rw [neg_add]; exact hu.2.plus hv.2 hp⟩
  zero_mem' := by
    have h := goes hp hx hx
    simpa using And.intro h h
  smul_mem' := by
    intro a u h
    rcases le_total 0 a with ha|ha
    · exact ⟨h.1.scale ha,by rw [← smul_neg]; exact h.2.scale ha⟩
    exact ⟨by simpa using h.2.scale (neg_nonneg.mpr ha),by simpa using h.1.scale (neg_nonneg.mpr ha)⟩

end EhrhartCaps.Nec
