module

public import Proofs.Cycle

@[expose] public noncomputable section

namespace PadicBetti.Affine

/-- At each step there is just one free wire. A superscript v in
`project v` stands for the translation associated to an input letter. -/
inductive Step
  | invert
  | project (v : ℕ)

namespace Step

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (a H : Module.End K V)

def diff : Step → Module.End K V
  | invert => a-1
  | project _ => H-1

/-- Linear expression for the output via the additional input u. -/
def wire (s : Step) (x u : V) : V :=
  match s with
  | invert => (a-1) u
  | project v => (a^v) x - (H-1) u

/-- One homogeneous equation. Uses only additions, subtractions and
translations, including the letter acting by a^v. -/
def check (s : Step) (x u : V) : V :=
  match s with
  | invert => (a-1) ((a-1) (wire a H invert x u) - x)
  | project v => (H-1) (wire a H (project v) x u)

variable (N : ℕ)

def ideal : Step → Module.End K V
  | invert => invOn N a
  | project v => cyc N H * a^v

def drive : Step → Module.End K V
  | invert => invOn N a * invOn N a
  | project v => invOn N H * a^v

variable {N a H} [NeZero (N : K)] (ha : a^N=1) (hh : H^N=1)

include ha in
theorem lift_inv (x : V) :
    (a-1) (invOn N a (invOn N a x)) = invOn N a x := by
  rw [← Module.End.mul_apply,inverse_eq ha,LinearMap.sub_apply,Module.End.one_apply,
    inverse_zero ha,sub_zero]

include ha hh in
theorem correct (s : Step) (x : V) : wire a H s x (drive a H N s x) = ideal a H N s x := by
  cases s with
  | invert => exact lift_inv ha x
  | project v =>
    simp only [wire,drive,ideal,Module.End.mul_apply]
    rw [← Module.End.mul_apply,inverse_eq hh,LinearMap.sub_apply,Module.End.one_apply,
      sub_sub_cancel]

include ha hh in
theorem feasible (s : Step) (x : V) : check a H s x (drive a H N s x) = 0 := by
  cases s with
  | invert =>
    rw [check,correct ha hh,ideal,← Module.End.mul_apply,inverse_eq ha,LinearMap.sub_apply 1 (cyc N a),
      Module.End.one_apply,sub_right_comm,sub_self,zero_sub,map_neg,cyc_fixed ha,neg_zero]
  | project v =>
    rw [check,correct ha hh,ideal,Module.End.mul_apply,cyc_fixed hh]

theorem no_jordan {z : V} (h : (a-1) z = 0) (e : cyc N a z = 0) : z=0 :=
  (cyc_id h).symm.trans e

include ha in
theorem no_jordan2 {z : V} (h : (a-1) ((a-1) z)=0) (e : cyc N a z=0) : z=0 :=
  no_jordan (no_jordan h (cyc_kill ha _)) e

include ha hh in
theorem criterion (s : Step) (x u : V) :
    check a H s x u = 0 ↔ diff a H s u = diff a H s (drive a H N s x) := by
  have he := feasible ha hh s x
  constructor
  · intro hu
    cases s with
    | invert =>
      simp only [check,wire,diff] at he hu ⊢
      apply sub_eq_zero.mp
      apply no_jordan2 ha
      · rw [map_sub,map_sub]
        simp only [map_sub,sub_eq_zero] at he hu
        rw [he,hu,sub_self]
      · rw [map_sub,cyc_kill ha,cyc_kill ha,sub_self]
    | project v =>
      simp only [check,wire,diff,map_sub,sub_eq_zero] at he hu ⊢
      apply sub_eq_zero.mp
      apply no_jordan (a := H) (N := N)
      · rw [map_sub,← hu,he,sub_self]
      · rw [map_sub,cyc_kill hh,cyc_kill hh,sub_self]
  · intro h
    cases s <;> simp only [check,wire,diff] at h he ⊢ <;> rw [h,he]

include ha hh in
theorem unique (s : Step) (x u : V) (h : check a H s x u=0) :
    wire a H s x u = ideal a H N s x := by
  rw [← correct ha hh]
  have e := (criterion ha hh s x u).mp h
  cases s <;> simp only [wire,diff] at e ⊢ <;> rw [e]

end Step
end PadicBetti.Affine
