module

public import Proofs.FockDot

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv Singular
noncomputable section
variable {V : Type*} [Fintype V] {n : ℕ}

def J (v : V → ℝ) : Form V (n+1) →ₗ[ℝ] Form V n := ∑ i, v i • I i

theorem J_apply (v : V → ℝ) (F : Form V (n+1)) : J v F = ∑ i, v i • I i F := by
  simp [J,LinearMap.sum_apply]

theorem alternating.J {F : Form V (n+1)} (h : alternating F) (v : V → ℝ) :
    alternating (J v F) := by
  rw [J_apply]
  exact alternating.sum fun i _ => (h.contract i).smul _

theorem adj {F : Form V n} {G : Form V (n+1)} (hf : alternating F) (hg : alternating G)
    (v : V → ℝ) : dot (E v F) G = dot F (J v G) := by
  rw [adjoint hf hg,J_apply,dot_sum']
  simp_rw [dot_smul']

theorem carJ (v w : V → ℝ) (F : Form V (n+1)) :
    J v (E w F) = (∑ i, v i * w i) • F - E w (J v F) := by
  rw [J_apply,J_apply,map_sum,sum_smul,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [car,smul_sub,smul_smul,map_smul]

theorem car0 (v w : V → ℝ) (F : Form V 0) :
    J v (E w F) = (∑ i, v i * w i) • F := by
  rw [J_apply,sum_smul]
  exact sum_congr rfl fun _ _ => by rw [vacuum,smul_smul]

theorem e_energy {F : Form V (n+1)} (h : alternating F) (v : V → ℝ) :
    dot (E v F) (E v F) = (∑ i, v i * v i) * dot F F - dot (J v F) (J v F) := by
  rw [adj h (h.create _),carJ,dot_sub',dot_smul',dot_comm F (E _ _),
    adj (h.J _) h]
theorem e_energy0 {F : Form V 0} (h : alternating F) (v : V → ℝ) :
    dot (E v F) (E v F) = (∑ i, v i * v i) * dot F F := by
  rw [adj h (h.create _),car0,dot_smul']

omit [Fintype V] in
theorem E_sub (v w : V → ℝ) (F : Form V n) : E (v-w) F = E v F - E w F := by
  ext; simp [E_apply,mul_sub,sub_mul,sum_sub_distrib]
omit [Fintype V] in
theorem E_smul (v : V → ℝ) (a : ℝ) (F : Form V n) : E (a • v) F = a • E v F := by
  ext; simp only [E_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq V]
def unit (i : V) (j : V) := if i=j then (1:ℝ) else 0
@[simp] theorem ei (v : V → ℝ) (F : Form V n) :
    ∑ i, v i • E (unit i) F = E v F := by
  ext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,E_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (x i)]
  · simp [unit];ring
  · intro j _ hj;simp [unit,hj]
  · simp

theorem sum_un (v : V → ℝ) (F : Form V n) :
    ∑ i, E (unit i) (v i • F) = E v F := by simp_rw [map_smul];exact ei _ _

omit [DecidableEq V] in
theorem slot_norm (F : Form V (n+1)) :
    ∑ i, dot (I i F) (I i F) = ((n:ℝ)+1) * dot F F := by
  simp only [dot,div_eq_mul_inv,← sum_mul]
  rw [mass_succ,← Fintype.sum_prod_type' (fun i x => I i F x * I i F x),
    ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => V) (fun x => F x * F x)]
  change (∑ x : V × (Fin n → V), F (put x.1 x.2) * F (put x.1 x.2)) * (mass n)⁻¹ =
    ((n:ℝ)+1) * ((∑ x : V × (Fin n → V), F (put x.1 x.2) * F (put x.1 x.2)) * _)
  have := mass_pos n;field_simp

end
end ProductVolume.Fock
