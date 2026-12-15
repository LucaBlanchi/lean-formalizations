module

public import Matrices.PrescribedCommutator

@[expose] public section

namespace Matrices.Prescribed
open Matrix Polynomial
noncomputable section

variable {K : Type*} [Field K] {a b c d : ℕ}
    (B : Matrix (Fin a) (Fin a) K) (B' : Matrix (Fin b) (Fin b) K)
    (C : Matrix (Fin c) (Fin c) K) (C' : Matrix (Fin d) (Fin d) K)
    (Y : Matrix (Fin a) (Fin b) K) (Z : Matrix (Fin c) (Fin d) K)

/-- The next-to-last shear is shared by every rational representative of the
adjacent pair. Only the current shear depends on the representatives. -/
def OffsetStep : Prop :=
  ∀ (v : Matrix (Fin b) (Fin d) K), v*C' = B'*v →
  ∀ X : Matrix (Fin a) (Fin d) K, ∃ u : Matrix (Fin a) (Fin c) K, u*C = B*u ∧
    ∀ (P : Matrix (Fin a) (Fin b) K) (Q : Matrix (Fin c) (Fin d) K),
    ∃ w : Matrix (Fin a) (Fin d) K,
      u * (Z + Q*C' - C*Q) - (Y + P*B' - B*P) * v + (w*C' - B*w) = X

theorem offsetStep_surjective (h : Function.Surjective (sylvester B C')) :
    OffsetStep B B' C C' Y Z := by
  intro v _ X
  refine ⟨0,by simp,?_⟩
  intro P Q
  obtain ⟨w,hw⟩ := h (X + (Y + P*B' - B*P)*v)
  change w*C' - B*w = _ at hw
  refine ⟨w,?_⟩
  rw [Matrix.zero_mul,hw]
  abel

theorem offsetStep_primary {f : K[X]} (hf : f.Separable)
    (hB : aeval B f = 0) (hC : aeval C f = 0) (hC' : aeval C' f = 0)
    (hz : Function.Injective (interProjection hf hC hC' Z).mulVec) :
    OffsetStep B B' C C' Y Z := by
  intro v hv X
  let z := interProjection hf hC hC' Z
  have hc : z*C' = C*z := interProjection_commutes hf hC hC' _
  obtain ⟨g,hg⟩ := z.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hz)
  let t := LinearMap.toMatrix' g
  have ht : t*z = 1 := by
    apply Matrix.toLin'.injective
    unfold t
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',hg]
  let u := interProjection hf hB hC ((X+Y*v)*t)
  have hu : u*C = B*u := interProjection_commutes hf hB hC _
  have he : interProjection hf hB hC' (u*Z) = interProjection hf hB hC' (X+Y*v) := by
    rw [projection_left hf hB hC hC' hu]
    change u * z = _
    unfold u
    rw [← projection_right hf hB hC hC' _ hc, Matrix.mul_assoc, ht, Matrix.mul_one]
  have hw : X + Y*v - u*Z ∈ LinearMap.range (sylvester B C') := by
    apply (Submodule.projection_apply_eq_zero_iff (sylvester_complement hf hB hC').symm).mp
    change interProjection hf hB hC' _ = 0
    rw [map_sub,he,sub_self]
  obtain ⟨w,hw⟩ := hw
  change w*C' - B*w = X + Y*v - u*Z at hw
  refine ⟨u,hu,?_⟩
  intro P Q
  refine ⟨w-u*Q+P*v,?_⟩
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u C,hu,Matrix.mul_assoc B u,hv]
  rw [show w*C' = _ from (sub_eq_iff_eq_add.mp hw)]
  abel


theorem offset_all {n : ℕ} (a b : Fin (n+1) → ℕ)
    (B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) K)
    (C : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (Y : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) K)
    (Z : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) K)
    (h : ∀ i : Fin n, OffsetStep (B i.castSucc) (B i.succ) (C i.castSucc) (C i.succ) (Y i) (Z i))
    (X : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) K) :
    ∃ v : ∀ i, Matrix (Fin (a i)) (Fin (b i)) K,
      (∀ i, v i*C i = B i*v i) ∧
      ∀ (P : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (a i.succ)) K)
        (Q : ∀ i : Fin n, Matrix (Fin (b i.castSucc)) (Fin (b i.succ)) K),
      ∃ w : ∀ i : Fin n, Matrix (Fin (a i.castSucc)) (Fin (b i.succ)) K,
        ∀ i : Fin n,
          v i.castSucc * (Z i + Q i*C i.succ - C i.castSucc*Q i) -
          (Y i + P i*B i.succ - B i.castSucc*P i) * v i.succ +
          (w i*C i.succ - B i.castSucc*w i) = X i := by
  let V (i : Fin (n+1)) := {v : Matrix (Fin (a i)) (Fin (b i)) K // v*C i = B i*v}
  let step (i : Fin n) (v : V i.succ) : V i.castSucc :=
    ⟨(h i v.val v.property (X i)).choose,(h i v.val v.property (X i)).choose_spec.1⟩
  let v (i : Fin (n+1)) : V i := Fin.reverseInduction (motive := V) ⟨0,by simp⟩ step i
  refine ⟨fun i => (v i).val,fun i => (v i).property,?_⟩
  intro P Q
  refine ⟨fun i => ((h i (v i.succ).val (v i.succ).property (X i)).choose_spec.2 (P i) (Q i)).choose,?_⟩
  intro i
  have he : v i.castSucc = step i (v i.succ) := by unfold v; rw [Fin.reverseInduction_castSucc]
  dsimp only
  rw [he]
  exact ((h i (v i.succ).val (v i.succ).property (X i)).choose_spec.2 (P i) (Q i)).choose_spec

end
end Matrices.Prescribed
