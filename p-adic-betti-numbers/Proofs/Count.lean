module

public import Proofs.Split
public import Proofs.Gates

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset Filter
open scoped Topology

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
variable {w u v : ℤ_[p]} {j : ℕ} {c : Bool}

def nullity (j : ℕ) (c : Bool) (K : Type) [Field K] (w u v : ℤ_[p]) (M : ℕ) :=
  Module.finrank K (Submodule.span K {r | valid j c K w u v M r})

/-- The sum of the nullities of finitely many systems of fixed size. -/
def total (K : Type) [Field K] (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) :=
  gates p M K r + (∑ j ∈ range p, j * nullity j false K b b b M) +
    nullity 1 true K w u v M

def projected (K : Type) [Field K] (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) :=
  gates p M K r + (∑ j ∈ range p, j * Module.finrank K (inputs j false K b b b M)) +
    Module.finrank K (inputs 1 true K w u v M)

variable [NeZero (p : K)]

theorem port_dim (l : Side → List Step) (i : Ports l) :
    Module.finrank K (LinearMap.ker (D p M K l i)) = p^M := by
  unfold D portOp
  cases (l i.fst).get i.snd with
  | project _ => exact dimension_H
  | invert =>
    have e := dimension_A (p := p) (M := M) K 1 (one_dvd _)
    rw [pow_one,mul_one] at e
    exact e

set_option maxHeartbeats 600000 in
theorem precise (hM : 4 ≤ M) :
    nullity j c K w u v M = Module.finrank K (inputs j c K w u v M) +
      (p^M * p^4 + Fintype.card (Ports (plan j c w u v M)) * p^M) := by
  have he : Submodule.span K {r | valid j c K w u v M r} = compiled j c K w u v M :=
    Submodule.span_eq (compiled j c K w u v M)
  rw [nullity,he,dimension_split,cut,dimension_A K _ (pow_dvd_pow p hM)]
  simp only [port_dim,sum_const,card_univ,smul_eq_mul]

theorem projected_mod (r : ℕ) (b w u v : ℤ_[p]) (n : ℕ) :
    (total K r b w u v (n+4) : ZMod (p^n)) = (projected K r b w u v (n+4) : ZMod (p^n)) := by
  have hz : (p : ZMod (p^n))^(n+4) = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  simp only [total,projected,precise (by omega : 4 ≤ n+4),Nat.cast_add,Nat.cast_mul,
    Nat.cast_sum,Nat.cast_pow,hz,zero_mul,mul_zero,add_zero]

theorem total_limit {r : ℕ} {b w u v : ℤ_[p]} {y : ℤ_[p]}
    (h : Tendsto (fun n => (projected K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 y)) :
    Tendsto (fun n => (total K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 y) := by
  have e : Tendsto (fun n => (total K r b w u v (n+4) : ℤ_[p]) -
      projected K r b w u v (n+4)) atTop (𝓝 0) := by
    apply tends_of_residues
    intro n
    rw [map_sub,map_natCast,map_natCast,projected_mod,sub_self,map_zero]
  simpa only [sub_add_cancel,zero_add] using e.add h

end PadicBetti.Affine
