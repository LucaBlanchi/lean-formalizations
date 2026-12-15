module

public import Matrices.PrescribedBlockTest
public import Matrices.PrescribedMovement
public import Matrices.PrescribedInputs

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

def Prefix (l : ℕ) (x : BlockIndex m → ℚ) :=
  ∀ s : Fin r,l ≤ s.val → ∀ i,x ⟨s,i⟩ = 0

theorem upper_prefix {M : BMat m} (h : Upper m M) {l : ℕ}
    {x : BlockIndex m → ℚ} (hx : Prefix m l x) : Prefix m l (M *ᵥ x) := by
  intro s hs i
  apply Finset.sum_eq_zero
  rintro ⟨t,j⟩ _
  change unpackBlock M s t i j * x ⟨t,j⟩ = 0
  by_cases ht : t < s
  · rw [h _ _ ht]; exact zero_mul _
  rw [hx t (hs.trans (le_of_not_gt ht)) j,mul_zero]

theorem rotate_comp (A : BMat m) (g h : GL (BlockIndex m) ℚ) :
    rotate m A (g*h) = rotate m (rotate m A g) h := by
  change h.inv*g.inv*A*(g.val*h.val) = h.inv*(g.inv*A*g.val)*h.val
  simp only [Matrix.mul_assoc]

theorem rotate_prefix {M : BMat m} {p : ℚ[X]} {l : ℕ}
    (h : ∀ x,aeval M p *ᵥ x = 0 ↔ Prefix m l x)
    (Q : GL (BlockIndex m) ℚ) (hq : Upper m Q.val) (hi : Upper m Q.inv) (x) :
    aeval (rotate m M Q) p *ᵥ x = 0 ↔ Prefix m l x := by
  have he (f : ℚ[X]) : Q.val * aeval (rotate m M Q) f = aeval M f * Q.val := by
    induction f using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add f g hf hg => rw [map_add,map_add,Matrix.mul_add,hf,hg,Matrix.add_mul]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval M),aeval_X,aeval_X,
        ← Matrix.mul_assoc,ih,Matrix.mul_assoc,rotate,← Matrix.mul_assoc Q.val,
        ← Matrix.mul_assoc Q.val,Q.val_inv,one_mul,Matrix.mul_assoc]
  have hx : Q.val *ᵥ (aeval (rotate m M Q) p *ᵥ x) = aeval M p *ᵥ (Q.val *ᵥ x) := by
    rw [mulVec_mulVec,he,← mulVec_mulVec]
  constructor
  · intro ha
    rw [ha,mulVec_zero] at hx
    have hh := upper_prefix m hi ((h _).mp hx.symm)
    rwa [mulVec_mulVec,Q.inv_val,one_mulVec] at hh
  intro ha
  have hh := (h _).mpr (upper_prefix m hq ha)
  rw [← hx] at hh
  have hd := congrArg Q.inv.mulVec hh
  simpa only [mulVec_mulVec,← Matrix.mul_assoc,Q.inv_val,one_mul,mulVec_zero] using hd

theorem data_rotate {M : BMat m} {B : FlagDiagonal m ℚ}
    (h : BlockData m M B) (d : BlockGL m ℚ) (v : blockUnipotent m ℚ)
    (hd : ∀ i,(d i).val * B i = B i * (d i).val) :
    BlockData m (rotate m M (blockPair m d v)⁻¹) B := by
  have ht := data_mul m (data_mul m (data_par m d v) h) (data_inv_par m d v)
  have he (i) : (d i).val * B i * (d i).inv = B i := by
    rw [hd,Matrix.mul_assoc,(d i).val_inv,Matrix.mul_one]
  simp only [he] at ht
  exact ht

end
end Matrices.Prescribed
