module

public import Proofs.ConvexLawMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

variable {A B H : Mat ι}

def hinge (v x : ℝ) := max (v-x) 0

theorem upper_hinge (ha : A.PosSemidef) (hh : H.PosSemidef) (hc : PosSemidef (1-H))
    (v : ℝ) : v*rt H - rt (H*A) ≤ test ha (hinge v) := by
  let V := (ha.isHermitian.eigenvectorUnitary : Mat ι)
  have hv : V*Vᴴ=1 := ha.isHermitian.eigenvectorUnitary.2.2
  have he : rt (H*A) = ∑ i, ha.isHermitian.eigenvalues i * weights V H i := by
    rw [rt,trace_mul_comm]
    conv_lhs => arg 1; arg 1; lhs; rw [←spec_id ha]
    exact rotate_trace _ _ _
  rw [he,←weights_sum V _ hv,Finset.mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := weights_pos V hh i
  have h2 := weights_pos V hc i
  rw [weights_sub,show weights V 1 i = 1 by simp [weights,mul_eq_one_comm.mp hv]] at h2
  rw [←sub_mul,hinge]
  exact (mul_le_mul (le_max_left ..) (sub_nonneg.mp h2) h1 (le_max_right ..)).trans_eq (mul_one _)

theorem lower_hinge (ha : A.PosSemidef) (v : ℝ) :
    ∃ S : Mat ι, PosSemidef (1-S*Sᴴ) ∧ Sᴴ=S ∧
    test ha (hinge v) = v*rt (S*Sᴴ) - rt (S*Sᴴ*A) := by
  let c := fun x : ℝ => if x ≤ v then (1:ℝ) else 0
  let S := spec ha c
  have hs : Sᴴ = S := (rotate_star _ _).eq
  have hc : S*Sᴴ = spec ha c := by
    rw [hs]
    unfold S
    rw [spec_mul]
    congr 1; funext x;unfold c;split <;> norm_num
  refine ⟨S,?_,hs,?_⟩
  · rw [hc,←one_smul ℂ (1:Mat ι),←Complex.ofReal_one,←spec_const ha,spec_sub]
    apply spec_pos
    intro i
    unfold c
    split <;> simp
  rw [hc,spec_rt]
  conv_rhs => rhs; arg 1; rhs; rw [←spec_id ha]
  rw [spec_mul,spec_rt,test,test,test,Finset.mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold hinge c
  simp only [id_eq]
  split <;> simp <;> linarith

theorem rank_one (ha : A.PosSemidef) (hb : B.PosSemidef) (X : Mat ι)
    (hx : PosSemidef (A + Xᴴ*X - B)) (i : ι) (hi : ∀ j, j ≠ i → ∀ k, X j k=0)
    {v : ℝ} (hv : 0 ≤ v) :
    test ha (hinge v) - test hb (hinge v) ≤ v+1 := by
  obtain ⟨S,hs,hs',he⟩ := lower_hinge ha v
  obtain ⟨H,hH,hH',h1,h2⟩ := clip S X (fun j => if j=i then 1 else 0)
    (fun j => by split <;> norm_num) (fun j hj => hi j (by intro h; simp [h] at hj))
    zero_le_one (by simpa only [Complex.ofReal_one,one_smul,hs'] using hs)
  have hh : PosSemidef (1-H) := by simpa using hs.add hH'
  have ht := upper_hinge hb hH hh v
  have hl := trace_pos_mul hH hx
  rw [Matrix.mul_sub,Matrix.mul_add,rt_sub,rt_add] at hl
  have hr := trace_pos_mul hH' ha
  rw [Matrix.sub_mul,rt_sub] at hr
  rw [rt_sub] at h1
  simp only [sum_ite_eq',mem_univ,↓reduceIte,one_mul] at h1 h2
  linarith only [he,ht,hl,hr,h2,mul_le_mul_of_nonneg_left h1 hv]

end Sampling

end ManovaMoments
