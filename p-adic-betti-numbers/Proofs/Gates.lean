module

public import Proofs.Fixed

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

/-- A single low-digit gate. The extra letter is a^d where d is 1 or p. -/
def gate (p M : ℕ) [Fact p.Prime] (K : Type) [Field K] (d : ℕ) : Submodule K (Grid p M K) :=
  LinearMap.ker (H p M K - 1) ⊓ LinearMap.ker (A p M K ^ d - 1)

theorem gate_dimension [NeZero (p : K)] {d : ℕ} [NeZero d] (hd : d ∣ p^M) :
    Module.finrank K (gate p M K d) = d := by
  have : NeZero ((p^M:ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  let π := ZMod.castHom hd (ZMod d)
  let f : (ZMod d → K) →ₗ[K] gate p M K d :=
    { toFun := fun g => ⟨fun _ y => g (π y), by
        rw [gate,Submodule.mem_inf]
        constructor
        · rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
          funext x y
          rfl
        · rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
          funext x y
          rw [A_apply]
          simp⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hb : Function.Bijective f := by
    constructor
    · intro g k h
      funext y
      have e : g (π y.val)=k (π y.val) :=
        congrFun (congrFun (congrArg Subtype.val h) 0) y.val
      simpa using e
    · intro g
      refine ⟨fun y => g.val 0 y.val,?_⟩
      apply Subtype.ext
      funext x y
      change g.val 0 ((π y).val : ZMod (p^M))=g.val x y
      have hy : (π y).val = y.val % d := by
        have h : π y=(y.val : ZMod d) := by rw [← map_natCast π y.val,ZMod.natCast_zmod_val]
        rw [h,ZMod.val_natCast]
      have h : g.val ∈ LinearMap.ker (A p M K ^ d - 1) := g.property.2
      rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at h
      rw [hy,← invariant h 0 _ ((y.val/d : ℕ) : ZMod (p^M)),← Nat.cast_mul,
        ← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
      have e : P p M K g.val = g.val := by
        rw [P_right]; exact cyc_id (by rw [← H_right]; exact LinearMap.mem_ker.mp g.property.1)
      rw [← e]
      rfl
  rw [← (LinearEquiv.ofBijective f hb).finrank_eq,Module.finrank_pi,ZMod.card]

def gates (p M : ℕ) [Fact p.Prime] (K : Type) [Field K] (r : ℕ) :=
  ∑ i ∈ range (p^4), Module.finrank K (gate p M K (if i < r then p else 1))

theorem gates_eq [NeZero (p : K)] {r : ℕ} (hr : r ≤ p^4) (hM : 0 < M) :
    gates p M K r = p^4 + (p-1)*r := by
  unfold gates
  have he (i : ℕ) : Module.finrank K (gate p M K (if i < r then p else 1)) =
      1 + (if i < r then p-1 else 0) := by
    have : NeZero (if i < r then p else 1) := ⟨by split; exact hp.out.ne_zero; exact one_ne_zero⟩
    apply Eq.trans (gate_dimension (K := K) (p := p) (M := M)
      (d := if i < r then p else 1) (by split; exact dvd_pow_self p hM.ne'; exact one_dvd _))
    split
    · rw [add_comm,Nat.sub_add_cancel hp.out.pos]
    · rw [add_zero]
  simp_rw [he,sum_add_distrib,← sum_filter]
  have e : (range (p^4)).filter (· < r) = range r := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e,sum_const,sum_const,card_range,card_range,smul_eq_mul,smul_eq_mul,mul_one,mul_comm r]

end PadicBetti.Affine
