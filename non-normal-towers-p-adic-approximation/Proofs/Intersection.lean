module

public import Proofs.Totient

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {V : Type} [AddCommGroup V] [Module ℚ V] {p d : ℕ}

lemma rank_intersection [Fact p.Prime] [FiniteDimensional ℚ V] (W : Submodule ℚ V)
    (T : Module.End ℚ V) (inv : ∀ z ∈ W, T z ∈ W)
    (ord : ∀ z ∈ W, (T^(p^(d+1))) z = z) :
    finrank ℚ (W ⊓ LinearMap.ker (T^(p^d)-1) : Submodule ℚ V) ≡ finrank ℚ W
      [MOD Nat.totient (p^(d+1))] := by
  let B : Module.End ℚ W := T.restrict inv
  have lift (m : ℕ) (v : W) : ((B^m) v).val = (T^m) v.val := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,←ih]
      rfl
  have period : B^(p^(d+1)) = 1 := by
    ext z
    rw [lift,ord z z.property]; rfl
  have eq : W ⊓ LinearMap.ker (T^(p^d)-1) = (LinearMap.ker (B^(p^d)-1)).map W.subtype := by
    ext z
    rw [Submodule.mem_inf,Submodule.mem_map]
    constructor
    · rintro ⟨hz,e⟩
      refine ⟨⟨z,hz⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      apply Subtype.ext
      rw [LinearMap.sub_apply,Submodule.coe_sub,lift]
      exact LinearMap.mem_ker.mp e
    · rintro ⟨y,hy,rfl⟩
      have hy' := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
      rw [LinearMap.sub_apply, Submodule.coe_sub,lift] at hy'
      exact ⟨y.property,LinearMap.mem_ker.mpr hy'⟩
  rw [eq, Submodule.finrank_map_subtype_eq,←(B^(p^d)-1).finrank_range_add_finrank_ker]
  exact ((Nat.modEq_zero_iff_dvd.mpr (cyclo_dim B period)).add_right _ |>.trans
    (by rw [zero_add])).symm

end NonNormalTower
