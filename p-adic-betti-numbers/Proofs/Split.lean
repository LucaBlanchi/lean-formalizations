module

public import Proofs.Compiler

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
variable {w u v : ℤ_[p]} {j : ℕ} {c : Bool}

abbrev Parameters (j : ℕ) (c : Bool) (K : Type) [Field K] (w u v : ℤ_[p]) (M : ℕ) :=
  inputs j c K w u v M × LinearMap.ker (cut p M K) ×
    ((i : Ports (plan j c w u v M)) → LinearMap.ker (D p M K (plan j c w u v M) i))

variable [NeZero (p : K)]

def encode : Parameters j c K w u v M →ₗ[K] compiled j c K w u v M where
  toFun x := ⟨(x.1.val, x.2.1.val + chooseCut p M K x.1.val,
    fun i => (x.2.2 i).val + C p M K _ i x.1.val),by
      apply (valid_iff _).mpr
      refine ⟨x.1.property,?_,fun i => ?_⟩
      · rw [map_add,LinearMap.mem_ker.mp x.2.1.property,zero_add,choose_spec]
      · rw [map_add,LinearMap.mem_ker.mp (x.2.2 i).property,zero_add]⟩
  map_add' x y := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Prod.ext
    · simp [add_add_add_comm]
    · funext i; simp [add_add_add_comm]
  map_smul' r x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Prod.ext
    · simp [smul_add]
    · funext i; simp [smul_add]

theorem encode_bijective :
    Function.Bijective (encode (j := j) (c := c) (K := K) (w := w) (u := u) (v := v)
      (M := M)) := by
  constructor
  · intro x y he
    have e : x.1.val = y.1.val := congrArg (fun z => z.val.1) he
    apply Prod.ext (Subtype.ext e)
    apply Prod.ext
    · apply Subtype.ext
      have h := congrArg (fun z => z.val.2.1) he
      change x.2.1.val + chooseCut p M K x.1.val = y.2.1.val + chooseCut p M K y.1.val at h
      rw [e] at h
      exact add_right_cancel h
    · funext i
      apply Subtype.ext
      have h := congrArg (fun z => z.val.2.2 i) he
      change (x.2.2 i).val + C p M K _ i x.1.val = (y.2.2 i).val + C p M K _ i y.1.val at h
      rw [e] at h
      exact add_right_cancel h
  · intro r
    obtain ⟨hx,hz,hu⟩ := (valid_iff _).mp r.property
    let x : inputs j c K w u v M := ⟨r.val.1,hx⟩
    refine ⟨(x,⟨r.val.2.1 - chooseCut p M K x.val,?_⟩,
      fun i => ⟨r.val.2.2 i - C p M K _ i x.val,?_⟩),?_⟩
    · rw [LinearMap.mem_ker,map_sub,hz,choose_spec,sub_eq_zero]
    · rw [LinearMap.mem_ker,map_sub,hu i,sub_eq_zero]
    · apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Prod.ext
      · exact sub_add_cancel _ _
      · funext i; exact sub_add_cancel _ _

theorem dimension_split :
    Module.finrank K (compiled j c K w u v M) =
      Module.finrank K (inputs j c K w u v M) +
      (Module.finrank K (LinearMap.ker (cut p M K)) +
      ∑ i, Module.finrank K (LinearMap.ker (D p M K (plan j c w u v M) i))) := by
  let e := LinearEquiv.ofBijective _ (encode_bijective (j := j) (c := c) (K := K)
    (w := w) (u := u) (v := v) (M := M))
  rw [← e.finrank_eq,Module.finrank_prod,Module.finrank_prod,Module.finrank_pi_fintype]

end PadicBetti.Affine
