module

public import Proofs.LayerSpan
public import Proofs.LayerScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Each centered pair and its sign twist form a two-channel block. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n} {u a c m t : ℝ}


def loss (i : Fin n) (B : End (Label n h)) (z : ℝ) : End (Label n h) :=
  B - z^2 • (oracle i).comp (B.comp (oracle i))

theorem oracle_self (i : Fin n) : self (oracle (h:=h) i) := by
  intro u v
  simp [dot,oracle,op,flip,mul_left_comm,mul_comm]

theorem loss_self (hB : self B) (i : Fin n) (z : ℝ) : self (loss i B z) := by
  intro x y
  change dot (B x - z^2 • oracle i (B (oracle i x))) y = dot x (B y - z^2 • oracle i (B (oracle i y)))
  rw [dot_sub,sub_right,dot_scale,scale_right]
  rw [hB,oracle_self i,hB,oracle_self i]

theorem loss_dot (i : Fin n) (B : End (Label n h)) (z : ℝ) (x : Vec (Label n h)) :
    dot (loss i B z x) x = dot (B x) x - z^2 * dot (B (oracle i x)) (oracle i x) := by
  change dot (B x - z^2 • oracle i (B (oracle i x))) x = _
  rw [dot_sub,dot_scale,oracle_self i]

theorem on_plane (hg : B g = m • g) (hf : B f = t • f)
    (ho : dot g f = 0) (hn : dot f f = (1-u^2)*dot g g) (a c : ℝ) :
    dot (B (a • g+c • f)) (a • g+c • f) = cost u m t a c * dot g g := by
  rw [map_add,map_smul,map_smul,hg,hf,addition,add_right,add_right]
  simp only [dot_scale,scale_right,dot_comm f g,ho,hn]
  unfold cost;ring

theorem flip_offset (i : Fin n) (u : ℝ) (g : Vec (Label n h)) :
    offset u i (flip g) = flip (offset u i g) := by
  rw [offset,offset,commute,map_sub,map_smul]

theorem rotated (g : Vec (Label n h)) (i : Fin n) (u a c : ℝ) :
    oracle i (a • g + c • offset u i g) =
      (u*a+(1-u^2)*c) • flip g + (a-u*c) • flip (offset u i g) := by
  rw [map_add,map_smul,map_smul,oracle,LinearMap.comp_apply,LinearMap.comp_apply,
    back,forward u,map_add,map_add,map_smul,map_smul,map_smul]
  ext;simp;ring

theorem block (hs : self B)
    (hg : B g = m • g) (hd : B (offset u i g) = t • offset u i g)
    (hf : B (flip g) = a • flip g) (ht : B (flip (offset u i g)) = c • flip (offset u i g))
    (ho : dot g (offset u i g) = 0)
    (he : ∀ x y, z^2 * cost u a c (u*x+(1-u^2)*y) (x-u*y) ≤ cost u m t x y) :
    g ∈ good (loss i B z) ∧ offset u i g ∈ good (loss i B z) := by
  let d := offset u i g
  let U := Submodule.span ℝ ({g,d} : Set (Vec (Label n h)))
  have hu : U ≤ good (loss i B z) := by
    refine local_good (loss_self hs i z) U ?_ ?_
    · intro v hv
      obtain ⟨x,y,rfl⟩ := Submodule.mem_span_pair.mp hv
      let l := u*x+(1-u^2)*y
      let k := x-u*y
      have hh : oracle i (B (oracle i (x • g+y • d))) =
          (u*(l*a)+(1-u^2)*(k*c)) • g + (l*a-u*(k*c)) • d := by
        rw [show oracle i (x • g+y • d) = l • flip g+k • flip d from rotated _ _ _ _ _,
          map_add,map_smul,map_smul,hf,ht,smul_smul,smul_smul]
        have hr := rotated (flip g) i u (l*a) (k*c)
        rwa [flip_offset,twice,twice] at hr
      have hgu : g ∈ U := Submodule.subset_span (by simp)
      have hdu : d ∈ U := Submodule.subset_span (by simp)
      change B (x • g+y • d) - z^2 • oracle i (B (oracle i (x • g+y • d))) ∈ U
      rw [hh,map_add,map_smul,map_smul,hg,hd]
      exact U.sub_mem (U.add_mem (U.smul_mem _ (U.smul_mem _ hgu))
        (U.smul_mem _ (U.smul_mem _ hdu))) (U.smul_mem _ (U.add_mem (U.smul_mem _ hgu) (U.smul_mem _ hdu)))
    intro v hv
    obtain ⟨x,y,rfl⟩ := Submodule.mem_span_pair.mp hv
    have hh := offset_norm ho
    have hj : dot (flip g) (flip d) = 0 := by rw [flip_dot,twice];exact ho
    have hk : dot (flip d) (flip d) = (1-u^2)*dot (flip g) (flip g) := by
      rw [flip_dot,twice,flip_dot,twice];exact hh
    unfold d
    rw [loss_dot,on_plane hg hd ho hh,rotated,on_plane hf ht hj hk,
      flip_dot,twice,←mul_assoc (z^2)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (he x y) (dot_nonneg _))
  exact ⟨hu (Submodule.subset_span (by simp)),hu (Submodule.subset_span (by simp [d]))⟩

end DirectProduct.Layers
