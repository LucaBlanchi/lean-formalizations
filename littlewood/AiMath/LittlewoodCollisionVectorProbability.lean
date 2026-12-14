module

public import AiMath.LittlewoodCollisionLattice
public import AiMath.LittlewoodPrimeCollisionProbability

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- The periodic vector at an exponent records its residue count, minus
the count in the final residue class. -/
theorem collisionPeriod_succ_coordinate (d i : ℕ) (j : Fin d) :
    collisionPeriod d (i+1) j=
      (if i%(d+1)=j.val then 1 else 0)-(if i%(d+1)=d then 1 else 0) := by
  have hq : 1<d+1 := by have := j.isLt; omega
  by_cases hi : i%(d+1)=d
  · have hm : (i+1)%(d+1)=0 := by
      rw [Nat.add_mod,hi,Nat.mod_eq_of_lt hq,Nat.mod_self]
    have hj : i%(d+1)≠j.val := by rw [hi]; have := j.isLt; omega
    have hne : d≠j.val := by have := j.isLt; omega
    simp [collisionPeriod,hm,collisionVector,hi,hne]
  · have ha : i%(d+1)<d := by have := Nat.mod_lt i (by omega : 0<d+1); omega
    have hm : (i+1)%(d+1)=i%(d+1)+1 := by
      rw [Nat.add_mod,Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt (by omega : i%(d+1)+1<d+1)]
    have he : (⟨(i+1)%(d+1),Nat.mod_lt _ (by omega)⟩ : Fin (d+1))=(⟨i%(d+1),ha⟩ : Fin d).succ := by
      apply Fin.ext
      exact hm
    rw [collisionPeriod,he]
    simp [collisionVector,Pi.single_apply,hi,eq_comm,Fin.ext_iff]

theorem residue_bit_sum_eq_block {q m : ℕ} (hq : 0<q)
    (w : Fin (q*m) → Bool) (r : Fin q) :
    (∑ i : Fin (q*m),if i.val%q=r.val then bitValue (w i) else 0)=
      (trueBitCount (residueBlockWordEquiv q m hq w r):ℤ) := by
  let e := residueProductEquiv q m hq
  have h := e.sum_comp (fun p : Fin q × Fin m => if p.1=r then bitValue (w (e.symm p)) else 0)
  have he (i : Fin (q*m)) : (e i).1=r ↔ i.val%q=r.val := Fin.ext_iff
  simp only [Equiv.symm_apply_apply,he] at h
  rw [Fintype.sum_prod_type] at h
  have hs (r' : Fin q) : (∑ j : Fin m,if r'=r then bitValue (w (e.symm (r',j))) else 0)=
      (if r'=r then ∑ j : Fin m,bitValue (w (e.symm (r',j))) else 0) := by
    by_cases hr : r'=r <;> simp [hr]
  simp_rw [hs] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  calc
    _ = ∑ j : Fin m,bitValue (residueBlockWordEquiv q m hq w r j) := h
    _ = _ := sum_bitValue_eq_trueBitCount _

noncomputable def collisionBitSum {d m : ℕ} (w : Fin ((d+1)*m) → Bool) : Fin d → ℤ :=
  ∑ i,bitValue (w i) • collisionPeriod d (i.val+1)

theorem collisionBitSum_coordinate {d m : ℕ} (w : Fin ((d+1)*m) → Bool) (j : Fin d) :
    collisionBitSum w j=(trueBitCount (residueBlockWordEquiv (d+1) m (by omega) w j.castSucc):ℤ)-
      (trueBitCount (residueBlockWordEquiv (d+1) m (by omega) w (Fin.last d)):ℤ) := by
  simp only [collisionBitSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,collisionPeriod_succ_coordinate,
    mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  have h₁ := residue_bit_sum_eq_block (by omega) w j.castSucc
  have h₂ := residue_bit_sum_eq_block (by omega) w (Fin.last d)
  simp only [Fin.val_castSucc] at h₁
  simp only [Fin.val_last] at h₂
  exact congrArg₂ (fun a b : ℤ => a-b) h₁ h₂

theorem collisionBitSum_eq_zero_iff {d m : ℕ} (w : Fin ((d+1)*m) → Bool) :
    collisionBitSum w=0 ↔ ∀ r : Fin (d+1),
      trueBitCount (residueBlockWordEquiv (d+1) m (by omega) w r)=
        trueBitCount (residueBlockWordEquiv (d+1) m (by omega) w (Fin.last d)) := by
  constructor
  · intro h r
    refine Fin.lastCases ?_ (fun j => ?_) r
    · rfl
    · have hc := congrFun h j
      rw [collisionBitSum_coordinate] at hc
      change (_:ℤ)-_=0 at hc
      exact_mod_cast sub_eq_zero.mp hc
  · intro h
    ext j
    rw [collisionBitSum_coordinate,h j.castSucc,sub_self]
    rfl

/-- The complete vector-zero event has exactly the binomial collision
probability, for arbitrary d+1 rather than only prime numbers of classes. -/
theorem uniformProbability_collision_vector_zero (d m : ℕ) :
    uniformProbability (fun w : Fin ((d+1)*m) → Bool => collisionBitSum w=0)=
      primeCollisionMass (d+1) m := by
  simp_rw [collisionBitSum_eq_zero_iff]
  rw [uniformProbability_equiv (residueBlockWordEquiv (d+1) m (by omega))
    (fun v : Fin (d+1) → Fin m → Bool => ∀ r,trueBitCount (v r)=trueBitCount (v (Fin.last d)))]
  exact uniformProbability_binomial_collision (d+1) m (by omega) (Fin.last d)

#print axioms uniformProbability_collision_vector_zero
end AiMath.Littlewood
