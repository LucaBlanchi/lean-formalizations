module

public import AiMath.QuantumAGZGramAlgorithmData
public import AiMath.QuantumAGZExtendByZero

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

noncomputable def gramFlag {κ : Type*} [Fintype κ] (b : Bool) :
    EuclideanSpace ℂ κ→ₗᵢ[ℂ]EuclideanSpace ℂ (Bool×κ) :=
  AiMath.QuantumAGZCompat.extendByZero ⟨fun k=>(b,k),fun _ _ h=>(Prod.mk.inj h).2⟩

@[simp] theorem gramFlag_apply {κ : Type*} [Fintype κ] (b c : Bool)
    (v : EuclideanSpace ℂ κ) (k : κ) :
    gramFlag b v (c,k)=if c=b then v k else 0 := by
  classical
  by_cases h : c=b
  · subst c
    rw [if_pos rfl]
    exact Function.Injective.extend_apply (fun _ _ h=>(Prod.mk.inj h).2) _ _ k
  · rw [if_neg h]
    apply AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero
    rintro ⟨k',hk'⟩
    exact h (Prod.mk.inj hk').1.symm

theorem gramFlag_inner {κ : Type*} [Fintype κ] (b c : Bool)
    (v w : EuclideanSpace ℂ κ) :
    inner ℂ (gramFlag b v) (gramFlag c w)=if b=c then inner ℂ v w else 0 := by
  by_cases h : b=c
  · subst c
    rw [if_pos rfl]
    exact (gramFlag b).inner_map_map v w
  · rw [if_neg h]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply]
    have he (flag : Bool) (k : κ) :
        gramFlag c w (flag,k)*star (gramFlag b v (flag,k))=0 := by
      rw [gramFlag_apply,gramFlag_apply]
      by_cases hfb : flag=b <;> by_cases hfc : flag=c <;> simp_all
    simp_rw [he]
    simp

theorem gramPhase_flag {n : ℕ} {κ : Type*} [Fintype κ]
    (label : κ→Option (Fin n)) (x : Cube n) (b : Bool) (v : EuclideanSpace ℂ κ) :
    gramPhase (fun k : Bool×κ=>label k.2) x (gramFlag b v)=gramFlag b (gramPhase label x v) := by
  ext k
  obtain ⟨c,k⟩:=k
  simp only [gramPhase,PiLp.toLp_apply,gramFlag_apply]
  split_ifs <;> simp

#print axioms gramFlag_inner
end AiMath.Quantum
