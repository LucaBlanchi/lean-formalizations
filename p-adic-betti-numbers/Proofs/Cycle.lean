module

public import Proofs.Fibre

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def cyc (N : ℕ) (a : Module.End K V) : Module.End K V :=
  (N : K)⁻¹ • ∑ i ∈ range N, a^i

def raw (N : ℕ) (a : Module.End K V) : Module.End K V :=
  (N : K)⁻¹ • ∑ i ∈ range N, (i : K) • a^i

/-- Fixed polynomial at a finite level. It inverts a−1 on the nontrivial
eigenspaces and vanishes on the invariant space. -/
def invOn (N : ℕ) (a : Module.End K V) : Module.End K V :=
  (1-cyc N a)*raw N a

variable {N : ℕ} {a : Module.End K V} (ha : a^N=1)

include ha in
theorem cyc_zero : (a-1)*cyc N a=0 ∧ cyc N a*(a-1)=0 := by
  simp only [cyc,mul_smul_comm,mul_geom_sum,smul_mul_assoc,geom_sum_mul,ha,
    sub_self,smul_zero,and_self]

include ha in
theorem cyc_kill (x : V) : cyc N a ((a-1) x)=0 := by
  rw [← Module.End.mul_apply,(cyc_zero ha).2,LinearMap.zero_apply]

include ha in
theorem cyc_fixed (x : V) : (a-1) (cyc N a x)=0 := by
  rw [← Module.End.mul_apply,(cyc_zero ha).1,LinearMap.zero_apply]

theorem cyc_id [NeZero (N : K)] {x : V} (hx : (a-1) x=0) : cyc N a x=x := by
  rw [LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at hx
  have e (i : ℕ) : (a^i) x=x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,hx]
  simp only [cyc,LinearMap.smul_apply,LinearMap.sum_apply,e,sum_const,card_range,
    ← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (NeZero.ne _)]

theorem weighted_end (a : Module.End K V) (N : ℕ) :
    (a-1) * (∑ i ∈ range N, (i : K) • a^i) =
      (N : K) • a^N - ∑ i ∈ range N, a^(i+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ (fun i => a^(i+1)),mul_add,ih,Nat.cast_succ,
      mul_smul_comm,sub_mul,one_mul,← pow_succ',add_smul,one_smul,smul_sub]
    abel

include ha in
theorem inverse_eq [NeZero (N : K)] : (a-1)*invOn N a = 1 - cyc N a := by
  have e : ∑ i ∈ range N, a^(i+1) = ∑ i ∈ range N, a^i := by
    simp_rw [pow_succ,← sum_mul]
    have h := geom_sum_mul a N
    rw [mul_sub,mul_one,ha,sub_self] at h
    exact sub_eq_zero.mp h
  rw [invOn,← mul_assoc,mul_sub,mul_one,(cyc_zero ha).1,sub_zero,
    raw,mul_smul_comm,weighted_end,e,ha,smul_sub,inv_smul_smul₀ (NeZero.ne _)]
  rfl

include ha in
theorem inverse_zero [NeZero (N : K)] (x : V) : cyc N a (invOn N a x)=0 := by
  rw [invOn,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,map_sub,
    cyc_id (cyc_fixed ha _),sub_self]

include ha in
theorem cyc_range [NeZero (N : K)] (x : V) :
    x ∈ LinearMap.range (a-1) ↔ cyc N a x=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact cyc_kill ha y
  · intro hx
    refine ⟨invOn N a x,?_⟩
    rw [← Module.End.mul_apply,inverse_eq ha,LinearMap.sub_apply,Module.End.one_apply,hx,sub_zero]

end PadicBetti.Affine
